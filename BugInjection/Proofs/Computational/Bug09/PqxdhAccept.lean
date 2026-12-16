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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.Bug09Witness
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import BugInjection.Proofs.Computational.SynPqxdh.PqxdhAcceptKit
import BugInjection.Proofs.Computational.SynOpk.MdpCommon

/-!
# Mutated `<Pqxdh as Handshake>::accept` Contract for `Synthetic/Bug09` (`Bug09.PqxdhAccept`)

Proves `bug09_pqxdh_accept_{atom,sym}_ok` for `synthetic-zero-base-key-pqxdh`, where
`PublicKey::is_canonical` on `their_ephemeral_key` is omitted and low-order DH2/DH3/DH4
errors are replaced with `[0u8; 32]` via `__rust_alloc_zeroed(32, 1)`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug09.PqxdhAccept

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 AtomSep
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustNoAllocShimSpec_frameX16
  rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey
  ChainKey SignalProtocolError)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolCryptoCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (kyberDecapsTermCallSpec_frameX16
  kyberDecapsTermCallSpec_frameX30 hkdfExpandMultiInfoAtom ProtocolExtSupplement)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurveAgreementResultOwn
  privateKeyCalculateAgreementSpec privateKeyCalculateAgreementSpec_frameX16
  privateKeyCalculateAgreementSpec_frameX30 private_key_calculate_agreement_sym_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractAtom)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_forget_ptsTo
  simdCsEq_refl memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptSym OptKeyPairAt RecipientParamsOwn pqxdhDeriveKeys)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (PqxdhAcceptResultOwn dealloc_no_refund_ok
  leBytes128_pair_of_len32 reaches_split_uninit simdCsEq_trans_csp)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom
  shiftAtomPl_atomAddr_self)
open BugInjection.Proofs.Computational.Tier1b.Bug09Witness (bug09BobPreDecapsOk bug09AcceptEval)
open BugInjection.Proofs.Computational.SynPqxdh.PqxdhAcceptKit
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (reaches_with_sub exit_sub liftSubSymOk)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30

abbrev bug09PqxdhAcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

abbrev mutantHkdfExtractAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutantHkdfExpandAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutantPqxdhInfoAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId

/-- Parameterized terminating `AbiSpec` for `<Pqxdh as Handshake>::accept(params @ x0, sret @ x8 : 104 B)`. -/
@[expose] def pqxdhAcceptSpecWith
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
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
      (preDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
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
        (acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

#derive_abi_frames pqxdhAcceptSpecWith

/-! ## 1. Internal Bundles, Shared Copy-Tail Sub-Atom & Error Tail (`+0x574..+0x598`) -/

private structure B09Env (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (F : ShaCompress) (Rep : EdPointRep)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) where
  m : MallocngIface onExit pl
  hpl : ProtocolPlacementCore pl
  rt : RuntimeSatisfiesModule pl
  hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps
  hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps
  hcode : ctx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom pl
  hcore : ctx ⊢ ProtocolCoreCtx pl
  hcrypto : ctx ⊢ ProtocolCryptoCtx pl
  hinfoRo : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl
  hro : ctx ⊢ ProtocolMergedRoCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec
  halloc_zeroed : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
    (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa 4928)
  hrel_ext : pl.atomAddr mutantHkdfExtractAtomId = pl.atomAddr hkdfExtractAtom.id
  hrel_exp : pl.atomAddr mutantHkdfExpandAtomId = pl.atomAddr hkdfExpandMultiInfoAtom.id
  hrel_info : pl.atomAddr mutantPqxdhInfoAtomId =
    pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  hnoven : ∀ r ∈ bug09PqxdhAcceptAtom.relocs, pl.veneerAt bug09PqxdhAcceptAtom.id r.offset = none

private structure B09In where
  rb0 : MachineRegs
  sretPtr : BitVec 64
  paramsPtr : BitVec 64
  ctBoxPtr : BitVec 64
  secPtr : BitVec 64
  dqP : Dfrac
  dqCt : Dfrac
  ourIk : IdentityKey
  ourIdSk : PrivateKey
  ourSpkKp : KeyPair
  theirIk : IdentityKey
  theirEk : PublicKey
  kpkPub : List (BitVec 8)
  kpkSec : List (BitVec 8)
  ctBs : List (BitVec 8)
  pad6 : List (BitVec 8)
  ourOpkKp : Option KeyPair
  selfSess : Bool
  physAvail : Nat
  slotsAvail : Nat
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_ge : 4944 ≤ rb0.sp.toNat
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hsec_ne : secPtr ≠ 0#64
  hsec_bnd : secPtr.toNat + 192 ≤ 2 ^ 64
  hpar304 : paramsPtr.toNat + 304 ≤ 2 ^ 64
  hpad6 : pad6.length = 6
  hkterm : bug09BobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
    Kyber1024DecapsTerminates kpkSec

private theorem B09In.sp_al (I : B09In) : (I.rb0.sp - 4944#64).toNat % 16 = 0 := by
  have := I.rb0.sp.isLt; have := I.hsp0; have := I.hsp_ge; bv_omega

private theorem B09In.sp20_bnd (I : B09In) : ((I.rb0.sp - 4944#64) + 0x20#64).toNat + 24 ≤ 2 ^ 64 := by
  have := I.rb0.sp.isLt; have := I.hsp_ge; bv_omega

section B09Proofs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {Rep : EdPointRep}
  {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}

private abbrev B09Post (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = I.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved I.rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow I.rb0.sp (4944 + pqxdhAcceptSubStack E.m) ∗
    ∃ₛ pa' sa' : Nat,
      ⌜I.physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ I.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
      PqxdhAcceptResultOwn E.m.Block I.sretPtr .full
        (bug09AcceptEval F kyberDecaps I.ourIdSk I.ourSpkKp I.theirIk I.theirEk
          I.kpkSec I.ctBs I.ourOpkKp) ∗
      RecipientParamsOwn E.m.Block I.paramsPtr I.ctBoxPtr I.dqP
        I.ourIk I.ourIdSk I.ourSpkKp I.theirIk I.theirEk I.kpkPub I.kpkSec I.ourOpkKp I.selfSess ∗
      RustBoxSliceOwn E.m.Block I.ctBoxPtr I.dqCt I.ctBs ∗ E.m.Heap pa' sa'

private abbrev B09DhRegsOk (I : B09In) (rb : MachineRegs) (n : Nat) : Prop :=
  rb.sp = I.rb0.sp - 4944#64 ∧ rb.x29 = I.rb0.sp - 80#64 ∧
  rb.x19 = I.sretPtr ∧ rb.x20 = I.secPtr ∧ rb.x21 = I.paramsPtr ∧
  rb.x22 = BitVec.ofNat 64 n ∧ HighCsEq I.rb0 rb

private abbrev B09DhFrameCore (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In) : SepProp :=
  let sp := I.rb0.sp - 4944#64
  ptsToUninit (sp + 0xc80#64) 1568 ∗ ptsToUninit (sp + 0x12a0#64) 96 ∗
  PqSaved80Pairs sp I.rb0 ∗ ptsToUninit I.sretPtr 104 ∗ E.m.Block I.secPtr 192 ∗
  PqParamsKeysAt I.paramsPtr I.dqP I.ourIk I.ourIdSk I.ourSpkKp I.theirIk I.theirEk ∗
  KemKeyPairOwn E.m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗
  PqParamsTailAt I.paramsPtr I.ctBoxPtr I.dqP I.selfSess I.pad6 ∗
  RustBoxSliceOwn E.m.Block I.ctBoxPtr I.dqCt I.ctBs

private abbrev B09DhFrame (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In) : SepProp :=
  let sp := I.rb0.sp - 4944#64
  ptsToUninit (sp + 0x20#64) 24 ∗ ptsToUninit (sp + 0x38#64) 3144 ∗
  OptKeyPairAt (I.paramsPtr + 0xe8#64) I.dqP I.ourOpkKp ∗ B09DhFrameCore E I

private abbrev B09DhState (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (secPre : List (BitVec 8)) (restLen : Nat) (pa sa : Nat) : SepProp :=
  let sp := I.rb0.sp - 4944#64
  StackBelow sp (pqxdhAcceptSubStack E.m) ∗
  PqVecHdr sp I.secPtr (BitVec.ofNat 64 secPre.length) ∗
  ptsTo I.secPtr .full secPre ∗
  ptsToUninit (I.secPtr + BitVec.ofNat 64 secPre.length) restLen ∗
  B09DhFrame E I ∗ E.m.Heap pa sa

private theorem b09_word64_lo_mask3 (b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (word64OfBytesLE [3#8, b1, b2, b3, b4, b5, b6, b7] 0)) &&& 1095216660735#64 = 3#64 := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE
    (xs := [3#8, b1, b2, b3, b4, b5, b6, b7]) (off := 0) (by simp)
  have hhd : BitVec.extractLsb' 0 8 (word64OfBytesLE [3#8, b1, b2, b3, b4, b5, b6, b7] 0) = 3#8 := by
    simpa [leBytes64] using congrArg List.head? hle
  generalize word64OfBytesLE [3#8, b1, b2, b3, b4, b5, b6, b7] 0 = w at hhd ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i
  have hbit : ∀ k < 8, w.getLsbD k = (3#8 : BitVec 8).getLsbD k := fun k hk => by
    simpa [BitVec.getLsbD_extractLsb', hk] using congrArg (fun x => x.getLsbD k) hhd
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · rw [hbit i h8]; interval_cases i <;> decide
  · have h3 : (3#64 : BitVec 64).getLsbD i = false := by
      simp [BitVec.getLsbD_ofNat]
      intro _
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 3 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
    by_cases h32 : i < 32
    · have hm : (1095216660735#64 : BitVec 64).getLsbD i = false := by interval_cases i <;> decide
      simp [hm, h3]
    · simp [h32, h3]

private theorem b09_dh_nonzero_prep {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa : Nat} (ptr : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (hne : (x25519Ref sk.bytes pk.bytes).toList ≠ List.replicate 32 0#8) :
    CurveAgreementResultOwn heap block pa sa ptr sk pk ⊢
      ∃ₛ dhBuf : BitVec 64,
        ⌜dhBuf ≠ 0#64 ∧ dhBuf.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full 0#64 ∗
        ptsTo (ptr + 8#64) .full (leBytes64 dhBuf ++ leBytes64 32#64) ∗
        ptsTo dhBuf .full (x25519Ref sk.bytes pk.bytes).toList ∗ block dhBuf 32 ∗
        heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  refine Entails.trans (unpack_curveAgr_ok ptr sk pk (beq_false_of_ne hne))
    (sepExists_mono fun dhBuf => pure_sepConj_elim_left fun ⟨_, _, hne', hbnd⟩ =>
      pure_sepConj_intro_left ⟨hne', hbnd⟩ ?_)
  rw [← pq_u64_pair_eq (ptr + 8#64), show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega]; sep_perm

private theorem b09_dh_zero_prep {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa : Nat} (ptr : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (hz : (x25519Ref sk.bytes pk.bytes).toList = List.replicate 32 0#8) :
    CurveAgreementResultOwn heap block pa sa ptr sk pk ⊢
      ∃ₛ pad15 : List (BitVec 8),
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ pad15.length = 15⌝ ∗
        ptsToU64 ptr .full 1#64 ∗ ptsTo (ptr + 8#64) .full (3#8 :: pad15) ∗ heap pa sa := by
  dsimp only [CurveAgreementResultOwn]; rw [beq_iff_eq.mpr hz]; simp only [↓reduceIte]; exact Entails.rfl

private theorem B09Env.st_agr (E : B09Env onExit pl ctx F Rep kyberDecaps)
    (sret sk pk : BitVec 64) (dqSk dqPk : Dfrac) (skV : PrivateKey) (pkV : PublicKey) (pa sa : Nat) :
    (privateKeyCalculateAgreementSpec E.m sret sk pk dqSk dqPk skV pkV pa sa).stackNeed ≤
      pqxdhAcceptSubStack E.m := by
  dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega

private theorem B09Env.st_zeroed (E : B09Env onExit pl ctx F Rep kyberDecaps) :
    4928 ≤ pqxdhAcceptSubStack E.m := by unfold pqxdhAcceptSubStack; omega

private theorem B09Env.st_free (E : B09Env onExit pl ctx F Rep kyberDecaps) :
    E.m.freeStackNeed ≤ pqxdhAcceptSubStack E.m := by unfold pqxdhAcceptSubStack; omega

private abbrev B09DhOut (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (off : Nat) (secOut : List (BitVec 8)) (restLen pa sa : Nat)
    (Frame : SepProp) (Q : BitVec 64 → SepProp) : Prop :=
  ∀ rbOut, B09DhRegsOk I rbOut secOut.length →
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + BitVec.ofNat 64 (off + 0x1c))
      (ctx ∗ regsOwn rbOut ∗ StackBelow (I.rb0.sp - 4944#64) (pqxdhAcceptSubStack E.m) ∗
        PqVecHdr (I.rb0.sp - 4944#64) I.secPtr (BitVec.ofNat 64 secOut.length) ∗
        ptsTo I.secPtr .full secOut ∗
        ptsToUninit (I.secPtr + BitVec.ofNat 64 secOut.length) restLen ∗
        E.m.Heap pa sa ∗ Frame) Q

private abbrev B09Bud (I : B09In) (k pa sa : Nat) : Prop :=
  k * mallocPhysCost 32 ≤ pa ∧ k * mallocSlotsCost 32 ≤ sa ∧
  I.physAvail - pqxdhAcceptPhysNeed ≤ pa - k * mallocPhysCost 32 ∧
  I.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - k * mallocSlotsCost 32

private theorem b09_bud_step {I : B09In} {k pa sa : Nat} (h : B09Bud I (k + 1) pa sa) :
    B09Bud I k (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  rcases h with ⟨h1, h2, h3, h4⟩; rw [Nat.add_mul, Nat.one_mul] at h1 h2 h3 h4
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem b09_32_calloc :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ CALLOC_ALLZEROP_ZERO_MAX := by decide

private theorem b09_forget_dh24_ok (addr dhBuf : BitVec 64) :
    (ptsToU64 addr .full 0#64 ∗ ptsTo (addr + 8#64) .full (leBytes64 dhBuf ++ leBytes64 32#64)) ⊢
      |==> ptsToUninit addr 24 :=
  pq_forget_dh24_split addr 0#64 _ (by simp [AtomSep.Pure.leBytes64_length])

private def b09CopyTailAtom : CodeAtom :=
  carveSubAtom bug09PqxdhAcceptAtom "__b09_cp" 0x0168 0x1c

private theorem b09CopyTail_168 :
    checkSubCodeAtom bug09PqxdhAcceptAtom b09CopyTailAtom 0x0168 = true := by rfl_kernel
private theorem b09CopyTail_1f4 :
    checkSubCodeAtom bug09PqxdhAcceptAtom b09CopyTailAtom 0x01f4 = true := by rfl_kernel
private theorem b09CopyTail_2cc :
    checkSubCodeAtom bug09PqxdhAcceptAtom b09CopyTailAtom 0x02cc = true := by rfl_kernel
private theorem b09_extract_sub :
    checkSubCodeAtom bug09PqxdhAcceptAtom
      (pqxdhExtractExpandAtom mutantHkdfExtractAtomId mutantHkdfExpandAtomId mutantPqxdhInfoAtomId)
      0x03d0 = true := by rfl_kernel

private theorem bug09_nv
    (hnoven : ∀ r ∈ bug09PqxdhAcceptAtom.relocs, pl.veneerAt bug09PqxdhAcceptAtom.id r.offset = none)
    (off : Nat) (hany : (bug09PqxdhAcceptAtom.relocs.any (fun r => r.offset == off)) = true) :
    pl.veneerAt bug09PqxdhAcceptAtom.id off = none := by
  obtain ⟨r, hr, ho⟩ := List.any_eq_true.mp hany
  exact (beq_iff_eq.mp ho) ▸ hnoven r hr

private theorem bug09_err_dealloc_tail (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (rb : MachineRegs) (pa sa : Nat) (ResFrame : SepProp) (Q : MachineRegs → SepProp)
    (hsp_rb : rb.sp = I.rb0.sp - 4944#64) (hx20 : rb.x20 = I.secPtr) (hsimd : HighCsEq I.rb0 rb)
    (hQ : ∀ rb',
      (StackBelow I.rb0.sp (4944 + pqxdhAcceptSubStack E.m) ∗ ResFrame ∗ E.m.Heap pa sa) ⊢ Q rb') :
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x574#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (I.rb0.sp - 4944#64) (pqxdhAcceptSubStack E.m) ∗
        ptsToUninit (I.rb0.sp - 4944#64) 0x1300 ∗ PqSaved80Pairs (I.rb0.sp - 4944#64) I.rb0 ∗
        ptsToUninit I.secPtr 192 ∗ E.m.Block I.secPtr 192 ∗ E.m.Heap pa sa ∗ ResFrame)
      (fun pc' => ⌜pc' = I.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved I.rb0 rb'⌝ ∗ regsOwn rb' ∗ Q rb') := by
  have hcode := E.hcode; have hnoven598 := bug09_nv E.hnoven 0x598 (by decide)
  have hsp_lt := I.rb0.sp.isLt; have hsp0 := I.hsp0; have hsp_ge := I.hsp_ge
  have hsec_ne := I.hsec_ne; have hsec_bnd := I.hsec_bnd; have hsp_al := I.sp_al
  rw [pq_regs_eq rb { rb with sp := I.rb0.sp - 4944#64, x20 := I.secPtr } (h20 := hx20) (hsp := hsp_rb)]
  dsimp only [PqSaved80Pairs]
  sym_steps to 0x598
  sym_bind_regs rbTail
  have hcs0 : CalleeSavedPreserved I.rb0 rbTail := by
    obtain ⟨hx25, hx26, hx27, d8, d9, d10, d11, d12, d13, d14, d15⟩ := hsimd
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx25, hx26, hx27, rfl, rfl, rfl,
      d8, d9, d10, d11, d12, d13, d14, d15⟩
  refine reaches_bupd_sub (pq_forget_saved80_merge4944 (I.rb0.sp - 4944#64) I.rb0)
    (by dsimp only [PqSaved80Pairs]; sep_frame; exact Entails.rfl) ?_
  sym_stack_free
  have hdealloc := dealloc_no_refund_ok E.m I.secPtr 192 pa sa E.hpl E.hrt E.hm
  have hfree_st :
      (freeBlockNoRefundSpec E.m.Heap E.m.Block I.secPtr 192 pa sa E.m.freeStackNeed).stackNeed ≤
      4944 + pqxdhAcceptSubStack E.m := by
    dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega
  rw [Nat.add_comm (pqxdhAcceptSubStack E.m) 4944]
  have htail_sp : rbTail.sp = I.rb0.sp := rfl
  sym_call hdealloc
  exact Entails.trans (by sep_perm) (hQ rb_ret)

private theorem bug09_dh_copy_tail (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (off : Nat) (hsub : checkSubCodeAtom bug09PqxdhAcceptAtom b09CopyTailAtom off = true)
    (rbM : MachineRegs) (srcPtr : BitVec 64)
    (secPre dh : List (BitVec 8)) (restLen pa sa : Nat) (Frame : SepProp) (Q : BitVec 64 → SepProp)
    (hsecPre : secPre.length = 64 ∨ secPre.length = 96 ∨ secPre.length = 128)
    (hdh32 : dh.length = 32)
    (hsrcNe : srcPtr ≠ 0#64) (hsrcBnd : srcPtr.toNat + 32 ≤ 2 ^ 64)
    (hregs : B09DhRegsOk I rbM secPre.length)
    (hx0M : rbM.x0 = I.secPtr + BitVec.ofNat 64 secPre.length)
    (hx2M : rbM.x2 = 32#64 := by rfl) (hx24M : rbM.x24 = 32#64 := by rfl)
    (hx1M : rbM.x1 = srcPtr := by rfl) (hx23M : rbM.x23 = srcPtr := by rfl)
    (hk : B09DhOut E I off (secPre ++ dh) restLen pa sa Frame Q) :
    let sp := I.rb0.sp - 4944#64
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rbM ∗ StackBelow sp (pqxdhAcceptSubStack E.m) ∗
        PqVecHdr sp I.secPtr (BitVec.ofNat 64 secPre.length) ∗
        ptsTo I.secPtr .full secPre ∗
        ptsToUninit (I.secPtr + BitVec.ofNat 64 secPre.length) 32 ∗
        ptsToUninit (I.secPtr + BitVec.ofNat 64 (secPre.length + 32)) restLen ∗
        ptsTo srcPtr .full dh ∗ E.m.Block srcPtr 32 ∗ E.m.Heap pa sa ∗ Frame) Q := by
  intro sp
  obtain ⟨hspM, hx29M, hx19M, hx20M, hx21M, hx22M, hsM⟩ := hregs
  have hsp_lt := I.rb0.sp.isLt; have hsp0 := I.hsp0; have hsp_ge := I.hsp_ge; have hsp_al := I.sp_al
  have hdst_le : (I.secPtr + BitVec.ofNat 64 secPre.length).toNat ≤ 18446744073709551584 := by
    have := I.hsec_bnd; rcases hsecPre with h | h | h <;> rw [h] <;> bv_omega
  have hfree_st := E.st_free
  have hlen_add : BitVec.ofNat 64 secPre.length + 32#64 = BitVec.ofNat 64 (secPre ++ dh).length := by
    rw [List.length_append, hdh32]; rcases hsecPre with h | h | h <;> simp [h]
  refine reaches_with_sub bug09PqxdhAcceptAtom b09CopyTailAtom off 0 E.hcode E.hpl.no_veneers
    hsub (by simp) (by sep_frame; exact Entails.rfl) fun _ hven => ?_
  have _ := hven b09CopyTailAtom.id 0x0; have _ := hven b09CopyTailAtom.id 0x18
  have hmc := liftSubSymOk bug09PqxdhAcceptAtom.id b09CopyTailAtom off
    (memcpy_in_rt (onExit := onExit) .full dh E.hpl E.hrt)
  have hde := liftSubSymOk bug09PqxdhAcceptAtom.id b09CopyTailAtom off
    (dealloc_no_refund_ok E.m srcPtr 32 pa sa E.hpl E.hrt E.hm)
  rw [pq_regs_eq rbM
    { rbM with sp := sp, x0 := I.secPtr + BitVec.ofNat 64 secPre.length, x1 := srcPtr, x2 := 32#64,
               x19 := I.sretPtr, x20 := I.secPtr, x21 := I.paramsPtr,
               x22 := BitVec.ofNat 64 secPre.length, x23 := srcPtr, x24 := 32#64,
               x29 := I.rb0.sp - 80#64 }
    (h0 := hx0M) (h1 := hx1M) (h2 := hx2M) (h19 := hx19M) (h20 := hx20M) (h21 := hx21M)
    (h22 := hx22M) (h23 := hx23M) (h24 := hx24M) (h29 := hx29M) (hsp := hspM)]
  dsimp only [PqVecHdr]
  sym_call hmc
  have hs1 := simdCsEq_trans_csp hsM.2.2.2 hcs
  sym_steps
  refine reaches_forget_ptsTo srcPtr 32 (by sep_frame; exact Entails.rfl) hdh32 ?_
  sym_call hde
  have hs2 := simdCsEq_trans_csp hs1 hcs
  refine exit_sub (pl := pl) bug09PqxdhAcceptAtom.id ctx (BitVec.ofNat 64 (off + 0x1c))
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine Reaches.mono_pre
    (by sep_rw [append_sec32 I.secPtr secPre dh secPre.length rfl hdh32
          (by rcases hsecPre with h | h | h <;> omega)]; exact Entails.rfl) ?_
  sym_bind_regs rbOut
  refine Reaches.mono_pre (by rw [hlen_add, List.length_append, hdh32]; dsimp only [PqVecHdr]; sep_perm)
    (hk rbOut ⟨rfl, rfl, rfl, rfl, rfl, hlen_add, highCsEq_of_simd hsM hs2⟩)

/-! ## 2. Post-Decaps & Shared Extract/Expand/`sret` Stage (`+0x320`) -/

private theorem bug09_post_decaps (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (rb : MachineRegs) (kpkSecBuf ctBuf : BitVec 64) (ctRest secPre : List (BitVec 8))
    (pa sa : Nat) (RestFrame : SepProp)
    (hregs : B09DhRegsOk I rb secPre.length) (hx23 : rb.x23 = ctBuf)
    (hsecPre_len : secPre.length = 128 ∨ secPre.length = 160)
    (hkpk_len : I.kpkSec.length = 3168) (hkpk_bnd : kpkSecBuf.toNat + 3168 ≤ 2 ^ 64)
    (hkpk_term : Kyber1024DecapsTerminates I.kpkSec)
    (hct_len : ctRest.length = 1568) (hct_bnd : ctBuf.toNat + 1569 ≤ 2 ^ 64)
    (hbud : B09Bud I 1 pa sa) :
    let sp := I.rb0.sp - 4944#64
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x320#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (pqxdhAcceptSubStack E.m) ∗
        PqVecHdr sp I.secPtr (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit (sp + 0x20#64) 3168 ∗ ptsToUninit (sp + 0xc80#64) 1568 ∗
        ptsToUninit (sp + 0x12a0#64) 96 ∗ PqSaved80Pairs sp I.rb0 ∗
        ptsToUninit I.sretPtr 104 ∗ ptsTo I.secPtr .full secPre ∗
        ptsToUninit (I.secPtr + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
        E.m.Block I.secPtr 192 ∗ ptsToU64 (I.paramsPtr + 0xd0#64) I.dqP kpkSecBuf ∗
        ptsTo kpkSecBuf I.dqP I.kpkSec ∗ ptsTo ctBuf I.dqCt (8#8 :: ctRest) ∗
        E.m.Heap pa sa ∗ RestFrame)
      (fun pc' => ⌜pc' = I.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved I.rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow I.rb0.sp (4944 + pqxdhAcceptSubStack E.m) ∗
        ∃ₛ pa' sa' : Nat,
          ⌜I.physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ I.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn E.m.Block I.sretPtr .full
            (.ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps I.kpkSec ctRest))) ∗
          ptsToU64 (I.paramsPtr + 0xd0#64) I.dqP kpkSecBuf ∗
          ptsTo kpkSecBuf I.dqP I.kpkSec ∗ ptsTo ctBuf I.dqCt (8#8 :: ctRest) ∗
          E.m.Heap pa' sa' ∗ RestFrame) := by
  intro sp
  obtain ⟨hsp_rb, hx29, hx19, hx20, hx21, hx22, hsimd⟩ := hregs
  have ⟨hpa_ge, hsa_ge, hpa_lo, hsa_lo⟩ : mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa ∧
      I.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32 ∧
      I.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32 := by
    simpa [B09Bud] using hbud
  have hcode := E.hcode
  have hsp_lt := I.rb0.sp.isLt; have hsp0 := I.hsp0; have hsp_ge := I.hsp_ge
  have hsec_ne := I.hsec_ne; have hsec_bnd := I.hsec_bnd; have hsp_al := I.sp_al
  have hsp_20_al : (sp + 0x20#64).toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp_c80_al : (sp + 0xc80#64).toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  obtain ⟨k0, kRest, hk_eq, hkRest_len⟩ := split_kpk3168 hkpk_len
  rcases ctRest with _ | ⟨c1, cRest⟩; · simp at hct_len
  have hcRest_len : cRest.length = 1567 := by simp at hct_len; omega
  have v338 := bug09_nv E.hnoven 0x338 (by decide); have v354 := bug09_nv E.hnoven 0x354 (by decide)
  have v364 := bug09_nv E.hnoven 0x364 (by decide); have v368 := bug09_nv E.hnoven 0x368 (by decide)
  have v374 := bug09_nv E.hnoven 0x374 (by decide); have v3b8 := bug09_nv E.hnoven 0x3b8 (by decide)
  have v50c := bug09_nv E.hnoven 0x50c (by decide)
  have hk_split : ptsTo kpkSecBuf I.dqP I.kpkSec =
      (ptsToU8 kpkSecBuf I.dqP k0 ∗ ptsTo (kpkSecBuf + 1#64) I.dqP kRest) :=
    hk_eq ▸ split_bytes_hd kpkSecBuf I.dqP k0 kRest (by omega)
  have hc_split := split_ct_b0_c0 ctBuf I.dqCt 8#8 c1 cRest (by omega)
  refine Reaches.mono_pre (by sep_rw [hk_split, hc_split]; exact Entails.rfl) ?_
  dsimp only [PqVecHdr]
  refine reaches_split_uninit (sp + 0x20#64) 1 3167 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 1 1567 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [pq_regs_eq rb
    { rb with sp := sp, x19 := I.sretPtr, x20 := I.secPtr, x21 := I.paramsPtr,
              x22 := BitVec.ofNat 64 secPre.length, x23 := ctBuf, x29 := I.rb0.sp - 80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h29 := hx29)
    (hsp := hsp_rb)]
  sym_steps to 0x338
  rw [orr_one_of_align16 (sp + 0x20#64) hsp_20_al]
  dsimp only [sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call (memcpy_in_rt (onExit := onExit) I.dqP kRest E.hpl E.hrt)
  have hs1 := simdCsEq_trans_csp hsimd.2.2.2 hcs
  sym_steps to 0x354
  rw [orr_one_of_align16 (sp + 0xc80#64) hsp_c80_al]
  dsimp only [sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call (memcpy_in_rt (onExit := onExit) I.dqCt cRest E.hpl E.hrt)
  have hs2 := simdCsEq_trans_csp hs1 hcs
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 k0) = k0 by bv_omega,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 c1) = c1 by bv_omega]
  refine Reaches.mono_pre
    (by have hk := pq_join_byte_hd sp 0x20#64 k0 kRest (by omega)
        have hc := pq_join_byte_hd sp 0xc80#64 c1 cRest (by omega)
        rw [← hk_eq] at hk; dsimp only [sp, ptsToU8] at hk hc
        simp only [BitVec.reduceAdd] at hk hc; sep_rw [hk, hc]; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x12a0#64) 32 64 (by decide)
    (by dsimp only [sp]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x364
  rw [show (I.rb0.sp - 80#64) - 0x60#64 = sp + 0x12a0#64 by dsimp only [sp]; bv_omega]
  have hsp_dec1 : (sp + 0x20#64).toNat + 3168 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_dec2 : (sp + 0xc80#64).toNat + 1568 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_dec3 : (sp + 0x12a0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hdec_st : 65536 ≤ pqxdhAcceptSubStack E.m := by unfold pqxdhAcceptSubStack; omega
  sym_call (E.hextSupp.kyber_decaps_term_ok (sp + 0x20#64) (sp + 0xc80#64) (sp + 0x12a0#64)
    .full .full I.kpkSec (c1 :: cRest))
  have hs3 := simdCsEq_trans_csp hs2 hcs
  sym_call (E.rt.rust_no_alloc_shim_ok (onExit := onExit) E.hrt)
  have hs4 := simdCsEq_trans_csp hs3 hcs
  sym_steps to 0x374
  sym_call (E.rt.rust_alloc_ok E.m pa sa E.hrt E.hm)
  have hs5 := simdCsEq_trans_csp hs4 hcs
  sym_open_inv as ⟨hss_ne, _, _, hss_bnd⟩
  sym_branch hoom_ss; · exfalso; simp [hss_ne] at hoom_ss
  set ss := kyberDecaps I.kpkSec (c1 :: cRest)
  have hss32 : ss.length = 32 := E.hextCrypto.decaps_len _ _ hkpk_len hct_len
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl] at hss_bnd ⊢
  rw [split_bytes32_qpair (sp + 0x12a0#64) ss hss32]
  sym_steps to 0x398
  sym_branch hgrow_ss
  · exfalso; rcases hsecPre_len with h | h <;> rw [h] at hgrow_ss <;> revert hgrow_ss <;> decide
  have hrem_eq : 192 - secPre.length = 32 + (192 - (secPre.length + 32)) := by
    rcases hsecPre_len with h | h <;> omega
  rw [hrem_eq]
  refine reaches_split_uninit (I.secPtr + BitVec.ofNat 64 secPre.length) 32
    (192 - (secPre.length + 32)) (by rcases hsecPre_len with h | h <;> omega)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x3b8
  refine reaches_forget_ptsTo rb_ret.x0 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  sym_call (dealloc_no_refund_ok E.m rb_ret.x0 32 (pa - mallocPhysCost 32)
    (sa - mallocSlotsCost 32) E.hpl E.hrt E.hm)
  have hs6 := simdCsEq_trans_csp hs5 hcs
  refine Reaches.mono_pre
    (by sep_rw [pq_append_qpair32 I.secPtr secPre ss secPre.length rfl hss32
          (by rcases hsecPre_len with h | h <;> omega)]; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x20#64) 3168 (by sep_frame; exact Entails.rfl) hkpk_len ?_
  refine reaches_split_uninit (sp + 0x20#64) 176 2992 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0xc80#64) 1568 (by sep_frame; exact Entails.rfl)
    (by simp [hcRest_len]) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 144 1424 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (pq_forget_ss32_merge96 (sp + 0x12a0#64) (word128OfBytesLE ss 0) (word128OfBytesLE ss 16))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  dsimp only [sp]
  sym_steps to 0x3d0
  sym_bind_regs rbExt
  have hsec_len_eq : BitVec.ofNat 64 secPre.length + 32#64 =
      BitVec.ofNat 64 (secPre ++ ss).length := by
    rw [List.length_append, hss32]; rcases hsecPre_len with h | h <;> simp [h]
  have hsec_lt59 : (secPre ++ ss).length < 2 ^ 59 := by
    rw [List.length_append, hss32]; rcases hsecPre_len with h | h <;> omega
  have hsec_tot_bnd : I.secPtr.toNat + (secPre ++ ss).length ≤ 2 ^ 64 := by
    rw [List.length_append, hss32]; rcases hsecPre_len with h | h <;> omega
  have hsp_bnd : sp.toNat + 4944 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsub_ext : 5120 ≤ pqxdhAcceptSubStack E.m := by unfold pqxdhAcceptSubStack; omega
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs E.hpl E.hrt
  refine Reaches.mono_pre
    (by rw [hsec_len_eq]
        sep_rw [← hk_split, ← hc_split]; dsimp only [sp]; sep_cancel)
    (pqxdh_extract_expand_sret_ok (block := E.m.Block) bug09PqxdhAcceptAtom 0x03d0
      mutantHkdfExtractAtomId mutantHkdfExpandAtomId mutantPqxdhInfoAtomId rbExt
      I.sretPtr I.secPtr (secPre ++ ss) (pqxdhAcceptSubStack E.m)
      (E.m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
      (ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full 192#64 ∗
        ptsToU64 (sp + 16#64) .full I.secPtr ∗
        ptsToU64 (sp + 24#64) .full (BitVec.ofNat 64 (secPre ++ ss).length) ∗
        ptsToUninit (sp + 0xd0#64) 2992 ∗ ptsToUninit (sp + 0xd10#64) 1424 ∗
        PqSaved80Pairs sp I.rb0 ∗
        ptsToUninit (I.secPtr + BitVec.ofNat 64 (secPre ++ ss).length) (192 - (secPre.length + 32)) ∗
        E.m.Block I.secPtr 192 ∗ ptsToU64 (I.paramsPtr + 0xd0#64) I.dqP kpkSecBuf ∗
        ptsTo kpkSecBuf I.dqP I.kpkSec ∗ ptsTo ctBuf I.dqCt (8#8 :: c1 :: cRest) ∗ RestFrame)
      E.hcode E.hpl.no_veneers b09_extract_sub E.hcrypto E.hinfoRo
      E.hrel_ext E.hrel_exp E.hrel_info
      (E.hextCrypto.sha256_compress_ok _ _) hmemcpy E.hmemset
      hsp_al hsp_bnd I.hsret104 hsec_tot_bnd hsec_lt59 hsub_ext
      rfl rfl rfl rfl hsec_len_eq rfl rfl (by dsimp only [rbExt, sp]; bv_omega)
      (hcont := fun rbE hspE hx19E hx20E hx21E _ hx25E hx26E hx27E _ hx29E hsimdE => ?_))
  have hs7 : HighCsEq I.rb0 rbE :=
    ⟨hx25E.trans hsimd.1, hx26E.trans hsimd.2.1, hx27E.trans hsimd.2.2.1, simdCsEq_trans hs6 hsimdE⟩
  have hfree_st := E.st_free
  rw [pq_regs_eq rbE
    { rbE with sp := sp, x19 := I.sretPtr, x20 := I.secPtr, x21 := 192#64,
               x29 := I.rb0.sp - 80#64 }
    (h19 := hx19E) (h20 := hx20E) (h21 := hx21E)
    (h29 := by rw [hx29E]; dsimp only [rbExt, sp]; bv_omega) (hsp := hspE)]
  dsimp only [PqSaved80Pairs]
  sym_steps to 0x50c
  refine reaches_bupd_sub
    (pq_sec_merge_192 I.secPtr (secPre ++ ss)
      (by rw [List.length_append, hss32]; rcases hsecPre_len with h | h <;> omega))
    (by rw [List.length_append, hss32]; sep_frame; exact Entails.rfl) ?_
  sym_call (dealloc_no_refund_ok E.m I.secPtr 192
    (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) E.hpl E.hrt E.hm)
  have hs8 := simdCsEq_trans_csp hs7.2.2.2 hcs
  sym_steps to 0x5b8
  refine reaches_bupd_sub (pq_forget_frame4864 sp I.secPtr (BitVec.ofNat 64 (secPre.length + 32)))
    (by dsimp only [sp]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub (pq_forget_saved80_merge4944 sp I.rb0)
    (by dsimp only [sp, PqSaved80Pairs]; sep_frame; exact Entails.rfl) ?_
  sym_stack_free
  rw [show sp + 4944#64 = I.rb0.sp by dsimp only [sp]; bv_omega]
  obtain ⟨hx25, hx26, hx27, _⟩ := hs7
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs8
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 32))
  refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 32))
  rw [pure_eq_emp ⟨hpa_lo, hsa_lo⟩, emp_sepConj]; sep_cancel

/-! ## 3. Kyber Ciphertext Header Validation (`+0x2e8..+0x320`) & Shared `+0x558` Error Tail -/

private def bug09CtEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (kpkSec ctBs secPre : List (BitVec 8)) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  match ctBs with
  | [] => .error .noKeyTypeIdentifier
  | b0 :: ctRest =>
    if b0 != 8#8 then .error (.badKeyType b0)
    else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
    else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest))

private theorem bug09_ct_err_finish (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (rbErr : MachineRegs) (w1 : BitVec 64) (secPre : List (BitVec 8))
    (tag : Nat) (err : SignalProtocolError) (pa sa : Nat) (ResFrame : SepProp)
    (hsp_rb : rbErr.sp = I.rb0.sp - 4944#64) (hx19 : rbErr.x19 = I.sretPtr)
    (hx20 : rbErr.x20 = I.secPtr) (hx8 : rbErr.x8 = w1)
    (hx9 : rbErr.x9 = speTagBaseWord + BitVec.ofNat 64 tag) (hsimd : HighCsEq I.rb0 rbErr)
    (hsecPre_len : secPre.length = 128 ∨ secPre.length = 160)
    (hcopy : isSpeCopyTag tag = true)
    (hmatch : ∀ pl40, pl40.length = 40 → SpeMatchesModel (.copy tag pl40) err)
    (hpa_lo : I.physAvail - pqxdhAcceptPhysNeed ≤ pa)
    (hsa_lo : I.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    let sp := I.rb0.sp - 4944#64
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x558#64)
      (ctx ∗ regsOwn rbErr ∗ StackBelow sp (pqxdhAcceptSubStack E.m) ∗
        PqVecHdr sp I.secPtr (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit (sp + 0x20#64) 3168 ∗ ptsToUninit (sp + 0xc80#64) 1568 ∗
        ptsToUninit (sp + 0x12a0#64) 96 ∗ PqSaved80Pairs sp I.rb0 ∗
        ptsToUninit I.sretPtr 104 ∗ ptsTo I.secPtr .full secPre ∗
        ptsToUninit (I.secPtr + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
        E.m.Block I.secPtr 192 ∗ E.m.Heap pa sa ∗ ResFrame)
      (fun pc' => ⌜pc' = I.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved I.rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow I.rb0.sp (4944 + pqxdhAcceptSubStack E.m) ∗
        ∃ₛ pa' sa' : Nat,
          ⌜I.physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ I.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn E.m.Block I.sretPtr .full (.error err) ∗ E.m.Heap pa' sa' ∗ ResFrame) := by
  intro sp
  have hcode := E.hcode; have hsp_al := I.sp_al
  dsimp only [PqVecHdr]
  rw [split_sret104_err I.sretPtr]
  refine reaches_mat_uninit (I.sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  refine reaches_mat_uninit (I.sretPtr + 32#64) 24 (by sep_frame; exact Entails.rfl) fun pay24 hpay24 => ?_
  refine reaches_mat_uninit (I.sretPtr + 56#64) 48 (by sep_frame; exact Entails.rfl) fun tail48 htail48 => ?_
  rw [pq_regs_eq rbErr
    { rbErr with sp := sp, x8 := w1, x9 := speTagBaseWord + BitVec.ofNat 64 tag,
                 x19 := I.sretPtr, x20 := I.secPtr }
    (h8 := hx8) (h9 := hx9) (h19 := hx19) (h20 := hx20) (hsp := hsp_rb)]
  sym_steps to 0x570; sym_branch hcap0; sym_bind_regs rbErr2
  refine reaches_bupd_sub
    (pq_sec_merge_192 I.secPtr secPre (by rcases hsecPre_len with h | h <;> omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hf_hdr := pq_forget_u64_3 (sp + 8#64) 192#64 I.secPtr (BitVec.ofNat 64 secPre.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_hdr
  refine reaches_bupd_sub hf_hdr (by sep_frame; exact Entails.rfl) ?_
  have hm_1300 := ptsToUninit_eq_segs sp [8, 24, 3168, 1568, 96] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hm_1300
  have hsret_pack := pack_sret_err_copy (block := E.m.Block) (sretPtr := I.sretPtr)
    (w1 := w1) (w2 := 1568#64) (tag := tag) (err := err)
    I.hsret104 hcopy hmatch hpad4 hpay24 htail48
  refine Reaches.mono_pre
    (by rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = 1568#64 by decide,
            show ptsTo I.sretPtr .full (leBytes32 (BitVec.truncate 32 1#64)) =
              ptsToU32 I.sretPtr .full 1#32 from rfl]
        sep_rw [← hm_1300, hsret_pack]; sep_perm)
    (bug09_err_dealloc_tail E I rbErr2 pa sa
      (PqxdhAcceptResultOwn E.m.Block I.sretPtr .full (.error err) ∗ ResFrame) _
      rfl rfl (highCsEq_simd_v8_15 hsimd)
      (fun _ => by
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
        rw [pure_eq_emp ⟨hpa_lo, hsa_lo⟩, emp_sepConj]; sep_perm))

private theorem bug09_from_2e8 (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (rb : MachineRegs) (secPre : List (BitVec 8)) (pa sa : Nat) (RestFrame : SepProp)
    (hregs : B09DhRegsOk I rb secPre.length)
    (hsecPre_len : secPre.length = 128 ∨ secPre.length = 160)
    (hkpk_term : (I.ctBs.head? == some 8#8) = true → (I.ctBs.length == 1569) = true →
      Kyber1024DecapsTerminates I.kpkSec)
    (hbud : B09Bud I 1 pa sa) :
    let res := bug09CtEval F kyberDecaps I.kpkSec I.ctBs secPre
    let sp := I.rb0.sp - 4944#64
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x2e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (pqxdhAcceptSubStack E.m) ∗
        PqVecHdr sp I.secPtr (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit (sp + 0x20#64) 3168 ∗ ptsToUninit (sp + 0xc80#64) 1568 ∗
        ptsToUninit (sp + 0x12a0#64) 96 ∗ PqSaved80Pairs sp I.rb0 ∗
        ptsToUninit I.sretPtr 104 ∗ ptsTo I.secPtr .full secPre ∗
        ptsToUninit (I.secPtr + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
        E.m.Block I.secPtr 192 ∗ KemKeyPairOwn E.m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗
        ptsToU64 (I.paramsPtr + 0xe0#64) I.dqP I.ctBoxPtr ∗
        RustBoxSliceOwn E.m.Block I.ctBoxPtr I.dqCt I.ctBs ∗ E.m.Heap pa sa ∗ RestFrame)
      (fun pc' => ⌜pc' = I.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved I.rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow I.rb0.sp (4944 + pqxdhAcceptSubStack E.m) ∗
        ∃ₛ pa' sa' : Nat,
          ⌜I.physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ I.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn E.m.Block I.sretPtr .full res ∗
          KemKeyPairOwn E.m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗
          ptsToU64 (I.paramsPtr + 0xe0#64) I.dqP I.ctBoxPtr ∗
          RustBoxSliceOwn E.m.Block I.ctBoxPtr I.dqCt I.ctBs ∗ E.m.Heap pa' sa' ∗ RestFrame) := by
  intro res sp
  obtain ⟨hsp_rb, hx29, hx19, hx20, hx21, hx22, hsimd⟩ := hregs
  have ⟨hpa_ge, hsa_ge, hpa_lo, hsa_lo⟩ : mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa ∧
      I.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32 ∧
      I.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32 := by
    simpa [B09Bud] using hbud
  have hcode := E.hcode; have hsp_al := I.sp_al
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  sym_open_inv as ⟨kpkPubBuf, kpkSecBuf, ctBuf, hkem32, hkpkPub_len, hkpkSec_len,
    hkpkPub_hdr16, hkpkPub_lt63, hkpkPub_ne, hkpkPub_bnd,
    hkpkSec_hdr16, hkpkSec_lt63, hkpkSec_ne, hkpkSec_bnd,
    hct_hdr16, hct_lt63, hct_ne, hct_bnd⟩
  have hpPub := pack_rustBoxSlice (block := E.m.Block) I.dqP hkpkPub_hdr16 hkpkPub_lt63 hkpkPub_ne hkpkPub_bnd
  have hpSec := pack_rustBoxSlice (block := E.m.Block) I.dqP hkpkSec_hdr16 hkpkSec_lt63 hkpkSec_ne hkpkSec_bnd
  have hpKpk := pack_kemKeyPair (block := E.m.Block) I.dqP hkem32 hkpkPub_len hkpkSec_len
  let hctErr := fun (rbE : MachineRegs) (w1 : BitVec 64) (tag : Nat) (err : SignalProtocolError)
      (ct : List (BitVec 8)) (hspE : rbE.sp = sp) (h19E : rbE.x19 = I.sretPtr) (h20E : rbE.x20 = I.secPtr)
      (h8E : rbE.x8 = w1) (h9E : rbE.x9 = speTagBaseWord + BitVec.ofNat 64 tag) (hsE : HighCsEq I.rb0 rbE)
      (hcopy : isSpeCopyTag tag = true)
      (hmatch : ∀ pl40, pl40.length = 40 → SpeMatchesModel (.copy tag pl40) err) =>
    pq_post_repack
      (A2 := fun pa' sa' =>
        KemKeyPairOwn E.m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗
        ptsToU64 (I.paramsPtr + 0xe0#64) I.dqP I.ctBoxPtr ∗
        RustBoxSliceOwn E.m.Block I.ctBoxPtr I.dqCt ct ∗ E.m.Heap pa' sa' ∗ RestFrame)
      (fun _ _ => by sep_perm)
      (bug09_ct_err_finish E I rbE w1 secPre tag err pa sa
        (KemKeyPairOwn E.m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub I.kpkSec ∗
          ptsToU64 (I.paramsPtr + 0xe0#64) I.dqP I.ctBoxPtr ∗
          RustBoxSliceOwn E.m.Block I.ctBoxPtr I.dqCt ct ∗ RestFrame)
        hspE h19E h20E h8E h9E hsE hsecPre_len hcopy hmatch
          (by rcases hbud with ⟨_, _, h, _⟩; omega) (by rcases hbud with ⟨_, _, _, h⟩; omega))
  rw [pq_regs_eq rb
    { rb with sp := sp, x19 := I.sretPtr, x20 := I.secPtr, x21 := I.paramsPtr,
              x22 := BitVec.ofNat 64 secPre.length, x29 := I.rb0.sp - 80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp_rb)]
  sym_steps to 0x2f0
  cases hctBs : I.ctBs with
  | nil =>
    rw [hctBs] at hct_lt63 hct_bnd
    sym_branch hct0; sym_steps to 0x558; sym_bind_regs rbErr
    have hpCt := pack_rustBoxSlice (block := E.m.Block) I.dqCt hct_hdr16 hct_lt63 hct_ne hct_bnd
    dsimp only [res, bug09CtEval]; rw [hctBs]
    refine Reaches.mono_pre (by sep_rw [hpPub, hpSec, hpKpk, hpCt]; sep_perm)
      (hctErr rbErr I.ctBoxPtr 7 .noKeyTypeIdentifier [] rfl rfl rfl rfl
        (by dsimp only [rbErr]; decide) (highCsEq_simd_v8_15 hsimd) (by decide)
        (fun _ _ => by intro _ h; cases h))
  | cons b0 ctRest =>
    rw [hctBs] at hct_lt63 hct_bnd hkpk_term
    have hct_nz : (b0 :: ctRest).length ≠ 0 := by simp
    have hpCt := pack_rustBoxSlice (block := E.m.Block) I.dqCt hct_hdr16 hct_lt63 hct_ne hct_bnd
    simp only [hct_nz, ↓reduceIte] at hpCt ⊢
    sym_branch hct0
    · exfalso; simp only [beq_iff_eq] at hct0
      have h0 : (BitVec.ofNat 64 (b0 :: ctRest).length).toNat = 0 := by rw [List.length_cons, hct0]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; simp at h0
    have hct_split_hd := split_bytes_hd ctBuf I.dqCt b0 ctRest
      (by simp only [List.length_cons] at hct_lt63; omega)
    rw [hct_split_hd]
    sym_steps to 0x300
    by_cases hb0 : b0 = 8#8
    · subst hb0
      sym_branch hbad_ty; sym_steps to 0x310
      by_cases hlen1569 : (8#8 :: ctRest).length = 1569
      · have hctRest_len : ctRest.length = 1568 := by simp at hlen1569; omega
        sym_branch hbad_len; · exfalso; rw [hctRest_len] at hbad_len; simp at hbad_len
        dsimp only [res, bug09CtEval]; rw [hctBs]
        simp only [show (8#8 != (8#8 : BitVec 8)) = false by decide,
          show ((8#8 :: ctRest).length != 1569) = false by simp [hlen1569],
          Bool.false_eq_true, ↓reduceIte]
        sym_steps to 0x31c
        sym_branch hbad_kpk; · exfalso; simp [hkpkSec_len] at hbad_kpk
        sym_bind_regs rbDec
        refine Reaches.mono_pre (by sep_rw [← hct_split_hd]; exact Entails.rfl) ?_
        have hinner := bug09_post_decaps E I rbDec kpkSecBuf ctBuf ctRest secPre pa sa
          (RustBoxSliceOwn E.m.Block (I.paramsPtr + 0xc0#64) I.dqP I.kpkPub ∗
            ptsToU64 ((I.paramsPtr + 0xc0#64) + 16#64 + 8#64) I.dqP (BitVec.ofNat 64 I.kpkSec.length) ∗
            (if I.dqP = .full then E.m.Block kpkSecBuf I.kpkSec.length else emp) ∗
            ptsToU64 (I.paramsPtr + 0xe0#64) I.dqP I.ctBoxPtr ∗ ptsToU64 I.ctBoxPtr I.dqCt ctBuf ∗
            ptsToU64 (I.ctBoxPtr + 8#64) I.dqCt (BitVec.ofNat 64 (8#8 :: ctRest).length) ∗
            (if I.dqCt = .full then E.m.Block ctBuf (8#8 :: ctRest).length else emp) ∗ RestFrame)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, highCsEq_simd_v8_15 hsimd⟩ rfl hsecPre_len hkpkSec_len
          (by rw [hkpkSec_len] at hkpkSec_bnd; exact hkpkSec_bnd)
          (hkpk_term rfl (by simp [hlen1569])) hctRest_len
          (by rw [hlen1569] at hct_bnd; exact hct_bnd) hbud
        refine Reaches.mono_pre ?_ (pq_post_repack ?_ hinner)
        · simp only [show I.kpkSec.length ≠ 0 by omega, ↓reduceIte,
            show (I.paramsPtr + 0xc0#64) + 16#64 = I.paramsPtr + 0xd0#64 by bv_omega]
          sep_rw [hpPub]; sep_cancel
        · intro _ _
          simp only [show I.kpkSec.length ≠ 0 by omega, ↓reduceIte] at hpSec
          rw [show I.paramsPtr + 0xd0#64 = (I.paramsPtr + 0xc0#64) + 16#64 by bv_omega]
          sep_rw [hpSec, hpKpk, hpCt]
          dsimp only [KemKeyPairOwn, RustBoxSliceOwn]; simp only [hct_nz, ↓reduceIte]; sep_perm
      · have hne_bv : BitVec.ofNat 64 (8#8 :: ctRest).length ≠ 1569#64 := by
          intro h; apply hlen1569; have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
        sym_branch hbad_len
        · refine Reaches.mono_pre (by sep_rw [← hct_split_hd]; exact Entails.rfl) ?_
          dsimp only [res, bug09CtEval]; rw [hctBs]
          simp only [show (8#8 != (8#8 : BitVec 8)) = false by decide,
            show ((8#8 :: ctRest).length != 1569) = true from bne_iff_ne.mpr hlen1569,
            Bool.false_eq_true, ↓reduceIte]
          sym_steps to 0x558; sym_bind_regs rbErr
          refine Reaches.mono_pre (by sep_rw [hpPub, hpSec, hpKpk, hpCt]; sep_perm)
            (hctErr rbErr (BitVec.ofNat 64 (ctRest.length + 1)) 34
              (.badKeyLength (8#8 :: ctRest).length) (8#8 :: ctRest) rfl rfl rfl rfl
              (by dsimp only [rbErr]; decide) (highCsEq_simd_v8_15 hsimd) (by decide)
              (fun _ _ => by intro _ h; cases h))
        · exfalso; exact hne_bv (by simpa using hbad_len)
    · have hne_zext : BitVec.zeroExtend 64 b0 ≠ 8#64 := by
        intro h; apply hb0; have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b0.isLt; omega)] at h1
        exact BitVec.eq_of_toNat_eq h1
      sym_branch hbad_ty
      · refine Reaches.mono_pre (by sep_rw [← hct_split_hd]; exact Entails.rfl) ?_
        dsimp only [res, bug09CtEval]; rw [hctBs]
        simp only [show (b0 != (8#8 : BitVec 8)) = true from bne_iff_ne.mpr hb0, ↓reduceIte]
        sym_steps to 0x558; sym_bind_regs rbErr
        refine Reaches.mono_pre (by sep_rw [hpPub, hpSec, hpKpk, hpCt]; sep_perm)
          (hctErr rbErr (BitVec.zeroExtend 64 b0) 31 (.badKeyType b0) (b0 :: ctRest) rfl rfl rfl rfl
            (by dsimp only [rbErr]; decide) (highCsEq_simd_v8_15 hsimd) (by decide)
            (fun _ _ => by intro _ h; cases h))
      · exfalso; exact hne_zext (by simpa using hbad_ty)

/-! ## 4. Modular DH2 / DH3 / DH4 Stages (`+0x0d4`, `+0x184`, `+0x210`) -/

local syntax "b09_dh_branch " term:max term:max ident ident term:max ident term:max term:max
    ident ident ident ident ident ident term:max num num num ident tactic : tactic

local macro_rules
  | `(tactic| b09_dh_branch $sk $pk $dh $hdhLen $secPre $hsec $hsecDisj $remLen
      $paIn $saIn $paOut $saOut $hsIn $hsA $fr $shimOff $allocOff $tailOff $tailSub $preT) => do
    let rbRet := Lean.mkIdent `rb_ret; let hcsI := Lean.mkIdent `hcs
    let onExitI := Lean.mkIdent `onExit; let E := Lean.mkIdent `E
    let I := Lean.mkIdent `I; let sp := Lean.mkIdent `sp; let hcont := Lean.mkIdent `hcont
    `(tactic| (
      by_cases hdz : $dh = List.replicate 32 0#8
      · refine Reaches.mono_pre
          (by sep_rw [b09_dh_zero_prep ($sp + 0x20#64) $sk $pk hdz]; exact Entails.rfl) ?_
        sym_open_inv as ⟨pad15, _, hpad15⟩
        sym_steps to $shimOff; sym_call (($E).rt.rust_no_alloc_shim_ok (onExit := $onExitI) ($E).hrt)
        have hsb := simdCsEq_trans_csp $hsA $hcsI
        sym_steps to $allocOff; sym_call (($E).halloc_zeroed $paIn $saIn)
        have hsc := simdCsEq_trans_csp hsb $hcsI
        set zPtr := ($rbRet).x0
        sym_open_inv as ⟨hz_ne, _, _, hz_bnd⟩
        rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl] at hz_bnd ⊢
        sym_branch hoom_z; · exfalso; simp [hz_ne] at hoom_z
        dsimp only [PqVecHdr]; sym_steps to $tailOff
        refine reaches_bupd_sub (pq_forget_dh24_split ($sp + 0x20#64) 1#64 (3#8 :: pad15) (by simp [hpad15]))
          (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbM
        refine Reaches.mono_pre (by rw [← hdz]; $preT)
          (bug09_dh_copy_tail $E $I $tailOff $tailSub rbM zPtr $secPre $dh $remLen $paOut $saOut
            $fr (B09Post $E $I) $hsecDisj $hdhLen hz_ne hz_bnd
            ⟨rfl, rfl, rfl, rfl, rfl, by rw [$hsec:term], highCsEq_of_simd $hsIn hsc⟩
            (by rw [$hsec:term]) (by dsimp only [rbM]; decide) (by dsimp only [rbM]; decide) rfl rfl $hcont)
      · refine Reaches.mono_pre
          (by sep_rw [b09_dh_nonzero_prep ($sp + 0x20#64) $sk $pk hdz]; exact Entails.rfl) ?_
        sym_open_inv as ⟨dhBuf, hdh_ne, hdh_bnd⟩
        dsimp only [PqVecHdr]; sym_steps to $tailOff
        refine reaches_bupd_sub (b09_forget_dh24_ok ($sp + 0x20#64) dhBuf)
          (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbM
        refine Reaches.mono_pre (by skip; $preT)
          (bug09_dh_copy_tail $E $I $tailOff $tailSub rbM dhBuf $secPre $dh $remLen $paOut $saOut
            $fr (B09Post $E $I) $hsecDisj $hdhLen hdh_ne hdh_bnd
            ⟨rfl, rfl, rfl, rfl, rfl, by rw [$hsec:term], highCsEq_of_simd $hsIn $hsA⟩
            (by rw [$hsec:term]) rfl rfl rfl rfl $hcont)))

private theorem bug09_dh4_stage (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (rb3 : MachineRegs) (pa4 sa4 : Nat)
    (hdh1_zero : (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList ≠
      List.replicate 32 0#8)
    (hregs : B09DhRegsOk I rb3 128) (hbud : B09Bud I 2 pa4 sa4) :
    let dh1 := (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList
    let dh2 := (x25519Ref I.ourIdSk.bytes I.theirEk.bytes).toList
    let dh3 := (x25519Ref I.ourSpkKp.privateKey.bytes I.theirEk.bytes).toList
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x210#64)
      (ctx ∗ regsOwn rb3 ∗ B09DhState E I (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) 64 pa4 sa4)
      (B09Post E I) := by
  intro dh1 dh2 dh3
  obtain ⟨hsp3, hx29, hx19, hx20, hx21, hx22, hs3⟩ := hregs
  have hcode := E.hcode; let sp := I.rb0.sp - 4944#64
  have hdh1_len : dh1.length = 32 := List.Vector.toList_length _
  have hdh2_len : dh2.length = 32 := List.Vector.toList_length _
  have hdh3_len : dh3.length = 32 := List.Vector.toList_length _
  have hsec128 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 := by
    simp [hdh1_len, hdh2_len, hdh3_len]
  have hdh1_beq : (dh1 == List.replicate 32 0#8) = false := beq_false_of_ne hdh1_zero
  have hsp_al := I.sp_al; have hsp20_bnd : (sp + 0x20#64).toNat + 24 ≤ 2 ^ 64 := I.sp20_bnd
  have hmerge24 : (ptsToUninit (sp + 0x20#64) 24 ∗ ptsToUninit (sp + 0x38#64) 3144) =
      ptsToUninit (sp + 0x20#64) 3168 := by
    simpa [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToUninit_eq_segs (sp + 0x20#64) [24, 3144] (by decide)).symm
  have hkterm_fn : (I.ctBs.head? == some 8#8) = true → (I.ctBs.length == 1569) = true →
      Kyber1024DecapsTerminates I.kpkSec := fun hh hl => I.hkterm (by
    dsimp only [bug09BobPreDecapsOk]
    rw [show (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList = dh1 from rfl,
        bne_iff_ne.mpr hdh1_zero, hh, hl]; rfl)
  dsimp only [B09DhState, B09DhFrame, B09DhFrameCore]; rw [hsec128]
  rw [pq_regs_eq rb3
    { rb3 with sp := sp, x19 := I.sretPtr, x20 := I.secPtr, x21 := I.paramsPtr,
               x22 := 128#64, x29 := I.rb0.sp - 80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp3)]
  cases hopk : I.ourOpkKp with
  | none =>
    dsimp only [OptKeyPairAt]; sym_open_inv as ⟨opkTail64, _, htail64⟩
    sym_steps to 0x2e8; sym_bind_regs rbNone
    have heval_eq :
        bug09AcceptEval F kyberDecaps I.ourIdSk I.ourSpkKp I.theirIk I.theirEk I.kpkSec I.ctBs none =
        bug09CtEval F kyberDecaps I.kpkSec I.ctBs (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) := by
      dsimp only [bug09AcceptEval, bug09CtEval]
      rw [show (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList = dh1 from rfl,
          hdh1_beq]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; rfl
    unfold B09Post; rw [hopk, heval_eq]
    refine Reaches.mono_pre
      (by rw [← hmerge24, hsec128]; simp only [Nat.reduceSub]; dsimp only [PqParamsTailAt]; sep_perm)
      (pq_post_repack (fun _ _ => by
        have hrp := repack_recipientParams_none (block := E.m.Block)
          (ctBoxPtr := I.ctBoxPtr) (dqP := I.dqP) (ourIk := I.ourIk) (ourIdSk := I.ourIdSk)
          (ourSpkKp := I.ourSpkKp) (theirIk := I.theirIk) (theirEk := I.theirEk)
          (kpkPub := I.kpkPub) (kpkSec := I.kpkSec) (selfSess := I.selfSess)
          I.hpar304 htail64 I.hpad6
        dsimp only [PqParamsTailAt] at hrp; sep_rw [hrp]; sep_perm)
        (bug09_from_2e8 E I rbNone (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) pa4 sa4
          (PqParamsKeysAt I.paramsPtr I.dqP I.ourIk I.ourIdSk I.ourSpkKp I.theirIk I.theirEk ∗
            ptsToU8 (I.paramsPtr + 0xe8#64) I.dqP 0#8 ∗ ptsTo ((I.paramsPtr + 0xe8#64) + 1#64) I.dqP opkTail64 ∗
            ptsToU8 (I.paramsPtr + 0x129#64) I.dqP (if I.selfSess then 1#8 else 0#8) ∗
            ptsTo (I.paramsPtr + 0x12a#64) I.dqP I.pad6)
          ⟨rfl, rfl, rfl, rfl, rfl, by rw [hsec128], highCsEq_simd_v8_15 hs3⟩ (Or.inl hsec128)
          hkterm_fn (by rcases hbud with ⟨h1, h2, h3, h4⟩; exact ⟨by omega, by omega, by omega, by omega⟩)))
  | some opk =>
    have v228 := bug09_nv E.hnoven 0x228 (by decide)
    have v234 := bug09_nv E.hnoven 0x234 (by decide)
    have v240 := bug09_nv E.hnoven 0x240 (by decide)
    have ⟨hpa4_ge, hsa4_ge⟩ : mallocPhysCost 32 ≤ pa4 ∧ mallocSlotsCost 32 ≤ sa4 := by
      rcases hbud with ⟨h1, h2, _, _⟩; exact ⟨by omega, by omega⟩
    dsimp only [OptKeyPairAt, KeyPairAt, PqParamsKeysAt, PqParamsTailAt]
    sym_open_inv as ⟨_, _⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x228
    have hdh4_st := E.st_agr (sp + 0x20#64) (I.paramsPtr + 0x109#64) (I.paramsPtr + 0xa0#64)
      I.dqP I.dqP opk.privateKey I.theirEk pa4 sa4
    sym_call (private_key_calculate_agreement_sym_ok E.m (sp + 0x20#64)
      (I.paramsPtr + 0x109#64) (I.paramsPtr + 0xa0#64) I.dqP I.dqP opk.privateKey I.theirEk pa4 sa4
      E.hpl E.rt E.hextCrypto E.hcore E.hro E.hrt E.hm E.hextSupp.subtle_black_box_dalek_ok)
    have hs_4a := simdCsEq_trans_csp hs3.2.2.2 hcs
    set dh4 := (x25519Ref opk.privateKey.bytes I.theirEk.bytes).toList
    have hdh4_len : dh4.length = 32 := List.Vector.toList_length _
    set pa5 := pa4 - mallocPhysCost 32; set sa5 := sa4 - mallocSlotsCost 32
    have hsec160 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4).length = 160 := by
      simp [hdh1_len, hdh2_len, hdh3_len, hdh4_len]
    let Dh4Fr : SepProp :=
      ptsToUninit (sp + 0x20#64) 3168 ∗ B09DhFrameCore E I ∗
      ptsToU8 (I.paramsPtr + 0xe8#64) I.dqP 1#8 ∗
      PublicKeyAt (I.paramsPtr + 0xe9#64) I.dqP opk.publicKey ∗
      PrivateKeyAt (I.paramsPtr + 0x109#64) I.dqP opk.privateKey
    have hcont : B09DhOut E I 0x02cc (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4)
        32 pa5 sa5 Dh4Fr (B09Post E I) := fun rb4Out hregs4 => by
      have heval_eq :
          bug09AcceptEval F kyberDecaps I.ourIdSk I.ourSpkKp I.theirIk I.theirEk I.kpkSec I.ctBs (some opk) =
          bug09CtEval F kyberDecaps I.kpkSec I.ctBs (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4) := by
        dsimp only [bug09AcceptEval, bug09CtEval]
        rw [show (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList = dh1 from rfl,
            hdh1_beq]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      unfold B09Post; rw [hopk, heval_eq]
      refine Reaches.mono_pre
        (by dsimp only [Dh4Fr, B09DhFrameCore, PqParamsTailAt]; rw [hsec160]; simp only [Nat.reduceSub]; sep_perm)
        (pq_post_repack (fun _ _ => by
          have hrp := repack_recipientParams_some (block := E.m.Block)
            (ctBoxPtr := I.ctBoxPtr) (dqP := I.dqP) (ourIk := I.ourIk) (ourIdSk := I.ourIdSk)
            (ourSpkKp := I.ourSpkKp) (theirIk := I.theirIk) (theirEk := I.theirEk)
            (kpkPub := I.kpkPub) (kpkSec := I.kpkSec) (opk := opk) (selfSess := I.selfSess)
            I.hpar304 I.hpad6
          dsimp only [PqParamsTailAt] at hrp; sep_rw [hrp]; sep_perm)
          (bug09_from_2e8 E I rb4Out (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4) pa5 sa5
            (PqParamsKeysAt I.paramsPtr I.dqP I.ourIk I.ourIdSk I.ourSpkKp I.theirIk I.theirEk ∗
              ptsToU8 (I.paramsPtr + 0xe8#64) I.dqP 1#8 ∗ PublicKeyAt (I.paramsPtr + 0xe9#64) I.dqP opk.publicKey ∗
              PrivateKeyAt (I.paramsPtr + 0x109#64) I.dqP opk.privateKey ∗
              ptsToU8 (I.paramsPtr + 0x129#64) I.dqP (if I.selfSess then 1#8 else 0#8) ∗
              ptsTo (I.paramsPtr + 0x12a#64) I.dqP I.pad6)
            hregs4 (Or.inr hsec160) hkterm_fn (b09_bud_step hbud)))
    refine reaches_split_uninit (I.secPtr + 128#64) 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hst_zeroed := E.st_zeroed; have h32_calloc := b09_32_calloc
    b09_dh_branch opk.privateKey I.theirEk dh4 hdh4_len
      (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) hsec128 (Or.inr (Or.inr hsec128)) 32
      pa4 sa4 pa5 sa5 hs3 hs_4a Dh4Fr 0x234 0x240 0x2cc b09CopyTail_2cc
      (dsimp only [Dh4Fr, B09DhFrameCore, PqVecHdr, PqParamsKeysAt, PqParamsTailAt]
       rw [← hmerge24, hsec128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_perm)

private theorem bug09_dh3_stage (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (rb2 : MachineRegs) (pa3 sa3 : Nat)
    (hdh1_zero : (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList ≠
      List.replicate 32 0#8)
    (hregs : B09DhRegsOk I rb2 96) (hbud : B09Bud I 3 pa3 sa3) :
    let dh1 := (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList
    let dh2 := (x25519Ref I.ourIdSk.bytes I.theirEk.bytes).toList
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x184#64)
      (ctx ∗ regsOwn rb2 ∗ B09DhState E I (List.replicate 32 0xff#8 ++ dh1 ++ dh2) 96 pa3 sa3)
      (B09Post E I) := by
  intro dh1 dh2
  obtain ⟨hsp2, hx29, hx19, hx20, hx21, hx22, hs2⟩ := hregs
  have ⟨hpa3_ge, hsa3_ge⟩ : mallocPhysCost 32 ≤ pa3 ∧ mallocSlotsCost 32 ≤ sa3 := by
    rcases hbud with ⟨h1, h2, _, _⟩; exact ⟨by omega, by omega⟩
  have hcode := E.hcode; let sp := I.rb0.sp - 4944#64
  have v190 := bug09_nv E.hnoven 0x190 (by decide)
  have v1a0 := bug09_nv E.hnoven 0x1a0 (by decide)
  have v1ac := bug09_nv E.hnoven 0x1ac (by decide)
  have hdh1_len : dh1.length = 32 := List.Vector.toList_length _
  have hdh2_len : dh2.length = 32 := List.Vector.toList_length _
  have hsec96 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2).length = 96 := by simp [hdh1_len, hdh2_len]
  have hsp_al := I.sp_al; have hsp20_bnd : (sp + 0x20#64).toNat + 24 ≤ 2 ^ 64 := I.sp20_bnd
  dsimp only [B09DhState, B09DhFrame, B09DhFrameCore, PqParamsKeysAt]; rw [hsec96]
  rw [pq_regs_eq rb2
    { rb2 with sp := sp, x19 := I.sretPtr, x20 := I.secPtr, x21 := I.paramsPtr,
               x22 := 96#64, x29 := I.rb0.sp - 80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp2)]
  sym_steps to 0x190
  have hdh3_st := E.st_agr (sp + 0x20#64) (I.paramsPtr + 0x60#64) (I.paramsPtr + 0xa0#64)
    I.dqP I.dqP I.ourSpkKp.privateKey I.theirEk pa3 sa3
  sym_call (private_key_calculate_agreement_sym_ok E.m (sp + 0x20#64) (I.paramsPtr + 0x60#64)
    (I.paramsPtr + 0xa0#64) I.dqP I.dqP I.ourSpkKp.privateKey I.theirEk pa3 sa3
    E.hpl E.rt E.hextCrypto E.hcore E.hro E.hrt E.hm E.hextSupp.subtle_black_box_dalek_ok)
  have hs_3a := simdCsEq_trans_csp hs2.2.2.2 hcs
  set dh3 := (x25519Ref I.ourSpkKp.privateKey.bytes I.theirEk.bytes).toList
  have hdh3_len : dh3.length = 32 := List.Vector.toList_length _
  set pa4 := pa3 - mallocPhysCost 32; set sa4 := sa3 - mallocSlotsCost 32
  have hcont : B09DhOut E I 0x01f4 (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3)
      64 pa4 sa4 (B09DhFrame E I) (B09Post E I) := fun rb3Out hregs3 =>
    Reaches.mono_pre (by dsimp only [B09DhState]; sep_perm)
      (bug09_dh4_stage E I rb3Out pa4 sa4 hdh1_zero
        (by rw [show (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 by
              simp [hdh1_len, hdh2_len, hdh3_len]] at hregs3; exact hregs3)
        (b09_bud_step hbud))
  refine reaches_split_uninit (I.secPtr + 96#64) 32 64 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hst_zeroed := E.st_zeroed; have h32_calloc := b09_32_calloc
  b09_dh_branch I.ourSpkKp.privateKey I.theirEk dh3 hdh3_len
    (List.replicate 32 0xff#8 ++ dh1 ++ dh2) hsec96 (Or.inr (Or.inl hsec96)) 64
    pa3 sa3 pa4 sa4 hs2 hs_3a (B09DhFrame E I) 0x1a0 0x1ac 0x1f4 b09CopyTail_1f4
    (rw [hsec96]; dsimp only [B09DhFrame, B09DhFrameCore, PqVecHdr, PqParamsKeysAt]
     simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_perm)

private theorem bug09_dh2_stage (E : B09Env onExit pl ctx F Rep kyberDecaps) (I : B09In)
    (rb1 : MachineRegs) (pa2 sa2 : Nat)
    (hdh1_zero : (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList ≠
      List.replicate 32 0#8)
    (hregs : B09DhRegsOk I rb1 64) (hbud : B09Bud I 4 pa2 sa2) :
    let dh1 := (x25519Ref I.ourSpkKp.privateKey.bytes I.theirIk.publicKey.bytes).toList
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0xd4#64)
      (ctx ∗ regsOwn rb1 ∗ B09DhState E I (List.replicate 32 0xff#8 ++ dh1) 128 pa2 sa2)
      (B09Post E I) := by
  intro dh1
  obtain ⟨hsp1, hx29, hx19, hx20, hx21, hx22, hs1⟩ := hregs
  have ⟨hpa2_ge, hsa2_ge⟩ : mallocPhysCost 32 ≤ pa2 ∧ mallocSlotsCost 32 ≤ sa2 := by
    rcases hbud with ⟨h1, h2, _, _⟩; exact ⟨by omega, by omega⟩
  have hcode := E.hcode; let sp := I.rb0.sp - 4944#64
  have v104 := bug09_nv E.hnoven 0x104 (by decide)
  have v114 := bug09_nv E.hnoven 0x114 (by decide)
  have v120 := bug09_nv E.hnoven 0x120 (by decide)
  have hdh1_len : dh1.length = 32 := List.Vector.toList_length _
  have hsec64 : (List.replicate 32 0xff#8 ++ dh1).length = 64 := by simp [hdh1_len]
  have hsp_al := I.sp_al; have hsp20_bnd : (sp + 0x20#64).toNat + 24 ≤ 2 ^ 64 := I.sp20_bnd
  dsimp only [B09DhState, B09DhFrame, B09DhFrameCore, PqParamsKeysAt]; rw [hsec64]
  rw [pq_regs_eq rb1
    { rb1 with sp := sp, x19 := I.sretPtr, x20 := I.secPtr, x21 := I.paramsPtr,
               x22 := 64#64, x29 := I.rb0.sp - 80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp1)]
  sym_steps to 0x104
  have hdh2_st := E.st_agr (sp + 0x20#64) (I.paramsPtr + 0x20#64) (I.paramsPtr + 0xa0#64)
    I.dqP I.dqP I.ourIdSk I.theirEk pa2 sa2
  sym_call (private_key_calculate_agreement_sym_ok E.m (sp + 0x20#64) (I.paramsPtr + 0x20#64)
    (I.paramsPtr + 0xa0#64) I.dqP I.dqP I.ourIdSk I.theirEk pa2 sa2
    E.hpl E.rt E.hextCrypto E.hcore E.hro E.hrt E.hm E.hextSupp.subtle_black_box_dalek_ok)
  have hs_2a := simdCsEq_trans_csp hs1.2.2.2 hcs
  set dh2 := (x25519Ref I.ourIdSk.bytes I.theirEk.bytes).toList
  have hdh2_len : dh2.length = 32 := List.Vector.toList_length _
  set pa3 := pa2 - mallocPhysCost 32; set sa3 := sa2 - mallocSlotsCost 32
  have hcont : B09DhOut E I 0x0168 (List.replicate 32 0xff#8 ++ dh1 ++ dh2)
      96 pa3 sa3 (B09DhFrame E I) (B09Post E I) := fun rb2Out hregs2 =>
    Reaches.mono_pre (by dsimp only [B09DhState]; sep_perm)
      (bug09_dh3_stage E I rb2Out pa3 sa3 hdh1_zero
        (by rw [show (List.replicate 32 0xff#8 ++ dh1 ++ dh2).length = 96 by
              simp [hdh1_len, hdh2_len]] at hregs2; exact hregs2)
        (b09_bud_step hbud))
  refine reaches_split_uninit (I.secPtr + 64#64) 32 96 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hst_zeroed := E.st_zeroed; have h32_calloc := b09_32_calloc
  b09_dh_branch I.ourIdSk I.theirEk dh2 hdh2_len
    (List.replicate 32 0xff#8 ++ dh1) hsec64 (Or.inl hsec64) 96
    pa2 sa2 pa3 sa3 hs1 hs_2a (B09DhFrame E I) 0x114 0x120 0x168 b09CopyTail_168
    (rw [hsec64]; dsimp only [B09DhFrame, B09DhFrameCore, PqVecHdr, PqParamsKeysAt]
     simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_perm)

end B09Proofs

/-! ## 5. Complete `<Pqxdh as Handshake>::accept` Contract (`bug09_pqxdh_accept_sym_ok`) -/

/-- Symbol-addressed `AbiCallOk` contract for `Synthetic/Bug09`'s `<Pqxdh as Handshake>::accept`,
matching `pqxdhAcceptSpecWith` at `bug09BobPreDecapsOk` and `bug09AcceptEval F kyberDecaps`. -/
theorem bug09_pqxdh_accept_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcode : ctx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hinfoRo : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (halloc_zeroed : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa 4928))
    (hsym : pl.symAddr pqxdhAcceptSym = pl.atomAddr bug09PqxdhAcceptAtom.id)
    (hrel_ext : pl.atomAddr mutantHkdfExtractAtomId = pl.atomAddr hkdfExtractAtom.id)
    (hrel_exp : pl.atomAddr mutantHkdfExpandAtomId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (hrel_info : pl.atomAddr mutantPqxdhInfoAtomId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hnoven : ∀ r ∈ bug09PqxdhAcceptAtom.relocs,
      pl.veneerAt bug09PqxdhAcceptAtom.id r.offset = none) :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
      (pqxdhAcceptSpecWith bug09BobPreDecapsOk (bug09AcceptEval F kyberDecaps)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  rw [hsym]
  let E : B09Env onExit pl ctx F Rep kyberDecaps :=
    ⟨m, hpl, rt, hextCrypto, hextSupp, hcode, hcore, hcrypto, hinfoRo, hro, hrt, hm,
      hmemset, halloc_zeroed, hrel_ext, hrel_exp, hrel_info, hnoven⟩
  have v02c := bug09_nv hnoven 0x2c (by decide); have v038 := bug09_nv hnoven 0x38 (by decide)
  have v068 := bug09_nv hnoven 0x68 (by decide); have v0b8 := bug09_nv hnoven 0xb8 (by decide)
  have v0d0 := bug09_nv hnoven 0xd0 (by decide)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [pqxdhAcceptSpecWith]
  sym_open_inv [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt]
    as ⟨pad6, hx8, hx0, hsretAl, hsret104, hkterm, hphysNeed, hslotsNeed, hpar304, hpad6,
        hidKp64, hspkKp64⟩
  sym_stack_alloc 4944
  let sp := rb0.sp - 4944#64
  have hsp_lt := rb0.sp.isLt; have hsub_stack : 4944 ≤ rb0.sp.toNat := by omega
  have hsp_al : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp20_bnd : (sp + 0x20#64).toNat + 24 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsub_0x1350 : rb0.sp - 80#64 - 0x1000#64 = sp + 0x300#64 := by dsimp only [sp]; bv_omega
  have hs0 : HighCsEq rb0 rb0 := ⟨rfl, rfl, rfl, simdCsEq_refl rb0⟩
  stack_frame split (rb0.sp - 4944#64) [8, 16, 8, 0x2e0, 8, 0x978, 0x620, 96, 16, 8, 8, 16, 16, 16]
  sym_steps to 0x2c
  rw [hx8, hx0]
  refine reaches_forget_ptsTo (sp + 0x300#64) 8 (by dsimp only [sp]; sep_frame; exact Entails.rfl)
    (AtomSep.Pure.leBytes64_length _) ?_
  have hmerge_3168 := ptsToUninit_eq_segs (sp + 0x20#64) [0x2e0, 8, 0x978] (by decide)
  dsimp only [sp] at hmerge_3168
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hmerge_3168
  refine Reaches.mono_pre (by sep_rw [← hmerge_3168]; exact Entails.rfl) ?_
  sym_call (rt.rust_no_alloc_shim_ok (onExit := onExit) hrt)
  have hs1 := simdCsEq_trans_csp (simdCsEq_refl rb0) hcs
  sym_steps to 0x38
  rw [Nat.add_sub_cancel_left 4944 (pqxdhAcceptSubStack m)]
  have h192n : (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat = 192 := rfl
  have hpa192 : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat ≤ physAvail := by
    rw [h192n]; dsimp [pqxdhAcceptPhysNeed] at hphysNeed; omega
  have hsa192 : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat ≤ slotsAvail := by
    rw [h192n]; dsimp [pqxdhAcceptSlotsNeed] at hslotsNeed; omega
  have hst_alloc : m.mallocStackNeed ≤ pqxdhAcceptSubStack m := by unfold pqxdhAcceptSubStack; omega
  have hfree_st := E.st_free
  sym_call (rt.rust_alloc_ok m physAvail slotsAvail hrt hm)
  have hs2 := simdCsEq_trans_csp hs1 hcs
  sym_open_inv as ⟨hsec_ne, _, _, hsec_bnd⟩
  sym_branch hoom192; · exfalso; simp [hsec_ne] at hoom192
  sym_bind_regs rbAlloc
  set secPtr := rbAlloc.x0
  rw [h192n] at hsec_bnd ⊢
  let I : B09In :=
    ⟨rb0, sretPtr, paramsPtr, ctBoxPtr, secPtr, dqP, dqCt, ourIk, ourIdSk, ourSpkKp,
      theirIk, theirEk, kpkPub, kpkSec, ctBs, pad6, ourOpkKp, selfSess, physAvail, slotsAvail,
      hsp0, hsub_stack, hsret104, hsec_ne, hsec_bnd, hpar304, hpad6, hkterm⟩
  refine reaches_split_uninit secPtr 32 160 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x20#64) 24 3144 (by decide)
    (by dsimp only [sp]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x68
  rw [ff32_eq_qpair, ← pq_u64_pair_eq (sp + 8#64),
      show rb0.sp - 80#64 - 4096#64 - 768#64 = sp by dsimp only [sp]; bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) = 192#64 by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 by decide,
      show (paramsPtr + 64#64) + 32#64 = paramsPtr + 0x60#64 by bv_omega]
  dsimp only [IdentityKeyAt]
  set pa1 := physAvail - mallocPhysCost 192; set sa1 := slotsAvail - mallocSlotsCost 192
  have hpa1_ge : mallocPhysCost 32 ≤ pa1 := by dsimp [pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega
  have hsa1_ge : mallocSlotsCost 32 ≤ sa1 := by dsimp [sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega
  have hdh1_st := E.st_agr (sp + 0x20#64) (paramsPtr + 0x60#64) (paramsPtr + 0x80#64)
    dqP dqP ourSpkKp.privateKey theirIk.publicKey pa1 sa1
  sym_call (private_key_calculate_agreement_sym_ok m (sp + 0x20#64) (paramsPtr + 0x60#64)
    (paramsPtr + 0x80#64) dqP dqP ourSpkKp.privateKey theirIk.publicKey pa1 sa1
    hpl rt hextCrypto hcore hro hrt hm hextSupp.subtle_black_box_dalek_ok)
  have hs3 := simdCsEq_trans_csp hs2 hcs
  set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  have hdh1_len : dh1.length = 32 := List.Vector.toList_length _
  by_cases hdh1_zero : dh1 = List.replicate 32 0#8
  · refine Reaches.mono_pre
      (by sep_rw [b09_dh_zero_prep (sp + 0x20#64) ourSpkKp.privateKey theirIk.publicKey hdh1_zero]; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh1Pad15, _, hdh1_pad15⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, tail8, rfl, htail8⟩ := split_byte_cons_16 dh1Pad15 hdh1_pad15
    have hdh1_16 :
        (ptsToU64 (sp + 0x20#64) .full 1#64 ∗
          ptsTo ((sp + 0x20#64) + 8#64) .full (3#8 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail8)) ⊢
        (ptsTo (sp + 0x20#64) .full (leBytes64 1#64 ++ [3#8, b1, b2, b3, b4, b5, b6, b7]) ∗
          ptsTo ((sp + 0x20#64) + 16#64) .full tail8) := by
      dsimp only [ptsToU64]
      rw [show (3#8 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail8) = [3#8, b1, b2, b3, b4, b5, b6, b7] ++ tail8 from rfl,
          ptsTo_append (by simp [htail8]), show [3#8, b1, b2, b3, b4, b5, b6, b7].length = 8 from rfl,
          show ((sp + 0x20#64) + 8#64) + 8#64 = (sp + 0x20#64) + 16#64 by bv_omega, ← sepConj_assoc,
          ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
      exact Entails.rfl
    refine Reaches.mono_pre (by sep_rw [hdh1_16]; exact Entails.rfl) ?_
    rw [split_sret104_err sretPtr]
    refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
    refine reaches_mat_uninit (sretPtr + 24#64) 8 (by sep_frame; exact Entails.rfl) fun w2bs hw2bs => ?_
    refine reaches_mat_uninit (sretPtr + 32#64) 24 (by sep_frame; exact Entails.rfl) fun pay24 hpay24 => ?_
    refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_frame; exact Entails.rfl) fun tail48 htail48 => ?_
    have hlo3 := b09_word64_lo_mask3 b1 b2 b3 b4 b5 b6 b7
    sym_steps to 0x84
    sym_branch hgt1
    · sym_steps to 0xdc
      sym_branch hne2
      · sym_steps to 0x574; sym_bind_regs rbErr1
        refine reaches_bupd_sub (pq_sec_merge_192 secPtr (List.replicate 32 0xff#8) (by decide))
          (by sep_frame; exact Entails.rfl) ?_
        have hf_hdr := pq_forget_u64_3 (sp + 8#64) 192#64 secPtr 32#64
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_hdr
        refine reaches_bupd_sub hf_hdr (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (sp + 0x20#64) 16 (by sep_frame; exact Entails.rfl)
          (by simp [AtomSep.Pure.leBytes64_length]) ?_
        refine reaches_forget_ptsTo ((sp + 0x20#64) + 16#64) 8 (by sep_frame; exact Entails.rfl) htail8 ?_
        have hm_1300 := ptsToUninit_eq_segs sp [8, 24, 16, 8, 3144, 1568, 96] (by decide)
        dsimp only [sp] at hm_1300
        simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hm_1300
        have heval_err : bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
            .error .invalidKeyAgreement := by
          dsimp only [bug09AcceptEval]
          rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList = dh1 from rfl,
              beq_iff_eq.mpr hdh1_zero]; rfl
        rw [heval_err]
        have hw2_eq : ptsTo (sretPtr + 24#64) .full w2bs =
            ptsTo (sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE w2bs 0)) := by
          rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := w2bs) (off := 0) (by omega),
              List.drop_zero, List.take_of_length_le (by omega)]
        rw [hw2_eq]
        have hpack1 := pack_sret_err_copy (block := m.Block) (sretPtr := sretPtr)
          (w1 := 0#64) (w2 := word64OfBytesLE w2bs 0) (tag := 10) (err := .invalidKeyAgreement)
          hsret104 (by decide) (fun _ _ => by intro _ h; cases h) hpad4 hpay24 htail48
        refine Reaches.mono_pre ?_
          (bug09_err_dealloc_tail E I rbErr1 pa1 sa1
            (PqxdhAcceptResultOwn m.Block sretPtr .full (.error .invalidKeyAgreement) ∗
              RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
              RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs)
            _ rfl rfl (highCsEq_of_simd hs0 hs3)
            (fun _ => by
              refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa1))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa1))
              rw [pure_eq_emp ⟨by dsimp [pa1, pqxdhAcceptPhysNeed]; omega,
                  by dsimp [sa1, pqxdhAcceptSlotsNeed]; omega⟩, emp_sepConj]; sep_perm))
        · have hrp := repack_recipientParams (block := m.Block)
            (ctBoxPtr := ctBoxPtr) (dqP := dqP) (ourIk := ourIk) (ourIdSk := ourIdSk)
            (ourSpkKp := ourSpkKp) (theirIk := theirIk) (theirEk := theirEk)
            (kpkPub := kpkPub) (kpkSec := kpkSec) (ourOpkKp := ourOpkKp) (selfSess := selfSess)
            hpar304 hpad6
          rw [show (9223372036854775818#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 10 by decide,
              show ptsTo sretPtr .full (leBytes32 (BitVec.truncate 32 1#64)) = ptsToU32 sretPtr .full 1#32 from rfl]
          dsimp only [PqSaved80Pairs, PqParamsKeysAt, PqParamsTailAt, IdentityKeyAt, I, sp] at hrp ⊢
          sep_rw [← hm_1300, hpack1, hrp]; sep_perm
      · exfalso; rw [hlo3] at hne2; revert hne2; decide
    · exfalso; rw [hlo3] at hgt1; revert hgt1; decide
  · refine Reaches.mono_pre
      (by sep_rw [unpack_curveAgr_ok (sp + 0x20#64) ourSpkKp.privateKey theirIk.publicKey
            (beq_false_of_ne hdh1_zero)]; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh1Buf, _, _, hdh1_ne, hdh1_bnd⟩
    refine Reaches.mono_pre (by sep_rw [pq_u64_pair_eq (sp + 0x20#64)]; exact Entails.rfl) ?_
    rw [show (sp + 0x20#64) + 16#64 = sp + 0x30#64 by bv_omega]
    refine reaches_split_uninit (secPtr + 32#64) 32 128 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0xb8
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 by decide]
    have hsec32_le : (secPtr + 32#64).toNat ≤ 18446744073709551584 := by bv_omega
    dsimp only [secPtr, rbAlloc] at hsec32_le
    sym_call (memcpy_in_rt (onExit := onExit) .full dh1 hpl hrt)
    have hs4 := simdCsEq_trans_csp hs3 hcs
    sym_steps to 0xd0
    set pa2 := pa1 - mallocPhysCost 32; set sa2 := sa1 - mallocSlotsCost 32
    refine reaches_forget_ptsTo dh1Buf 32 (by sep_frame; exact Entails.rfl) hdh1_len ?_
    sym_call (dealloc_no_refund_ok m dh1Buf 32 pa2 sa2 hpl hrt hm)
    have hs5 := simdCsEq_trans_csp hs4 hcs
    refine Reaches.mono_pre
      (by sep_rw [append_sec32 secPtr (List.replicate 32 0xff#8) dh1 32 (by decide) hdh1_len
            (by decide)]; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (sp + 0x20#64) 16 (by sep_frame; exact Entails.rfl)
      (by simp [AtomSep.Pure.leBytes64_length]) ?_
    refine reaches_forget_ptsTo (sp + 0x30#64) 8 (by sep_frame; exact Entails.rfl)
      (AtomSep.Pure.leBytes64_length _) ?_
    have hsp20_24 := ptsToUninit_eq_segs (sp + 0x20#64) [16, 8] (by decide)
    simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp20_24
    sym_bind_regs rb1Out
    exact Reaches.mono_pre
      (by dsimp only [I, B09DhState, B09DhFrame, B09DhFrameCore, PqVecHdr, PqSaved80Pairs,
            PqParamsKeysAt, PqParamsTailAt, IdentityKeyAt, sp]
          rw [show (List.replicate 32 0xff#8 ++ dh1).length = 64 by simp [hdh1_len]]
          sep_rw [← hsp20_24]; sep_perm)
      (bug09_dh2_stage E I rb1Out pa2 sa2 hdh1_zero
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, highCsEq_of_simd hs0 hs5⟩
        ⟨by dsimp [pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega,
         by dsimp [sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega,
         by dsimp [I, pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega,
         by dsimp [I, sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega⟩)

end BugInjection.Proofs.Computational.Bug09.PqxdhAccept
