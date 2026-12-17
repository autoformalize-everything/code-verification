/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
public import GeneratedLean.ProtocolAtoms
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd

/-!
# VDec Proof for `Historical/SmallSubgroup` `<Pqxdh as Handshake>::accept`

Proves `small_subgroup_accept_ok` over the canonical mutant `CodeAtom`
`smallSubgroupAcceptAtom` (`SmallSubgroupAcceptDecomp`) along the straight-line
happy path (`ourOpkKp = none`, non-zero X25519 agreements `DH1..DH3`, valid
1569-byte Kyber ciphertext, 3168-byte Kyber secret key, terminating
decapsulation) without requiring `ProtocolPlacementCore` or bundled
`Protocol*Ctx` contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails SepPersistent SepProp emp ptsTo ptsToU64 ptsToU8
  ptsToUninit ptsTo_append
)
open AtomSep.ObjLink (
  CodeAtomLoaded LinkPlacement RODataAtomLoaded RelocSite TargetRef
)
open CryptoGames.HKDF (hkdfExpand)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeyCalculateAgreementSpec privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem hkdfExtractAtom hkdfExtractRawBytes hkdfExtractRawBytes_length
  hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt PrivateKeyAt
  PublicKeyAt RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  OptKeyPairAt RecipientParamsOwn hkdfExpand_96_length pqxdhDeriveKeys
  pqxdhInfoBytes
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  forget_ptsTo forget_u64 orr_one_of_align16 uninit_merge uninit_merge_off
  uninit_split
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  PqxdhHmacStage PqxdhMutEnv intro_ro_pqxdhInfo_atom merge_sec_32
  open_curve_agree_ok open_rust_box_nz pack_ff32 pack_sret_ok pqxdhMutDp
  pqxdhMutEp pqxdhMutXp pqxdh_forget_dh_slot pqxdh_forget_hmac144_9
  pqxdh_forget_hmacAt_split6 pqxdh_forget_ss_pair pqxdh_forget_zero96
  pqxdh_lift_accept_ok pqxdh_merge_sec_ss pqxdh_pack_hmac144
  pqxdh_prep_hkdf_extract_stk pqxdh_repack_box pqxdh_repack_kem
  pqxdh_repack_opt_none pqxdh_split_cons pqxdh_split_cons2
  pqxdh_split_kpk_ct_stk split_hmac144_9_single split_okm96 split_sret104
  split_uninit144_9
)
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp (
  smallSubgroupAcceptAtom smallSubgroupAcceptHints smallSubgroupAcceptIR
  smallSubgroupAcceptMachCFG smallSubgroupAccept_all64
  smallSubgroupAccept_decompiled
)
open VDec.IR (IRReachesExit Val)
open VDec.Lift (
  CalleeAbiEnv abiCallSpec abiCallSpecSret calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret
  calleeEntryOk_data calleeEnvOfList
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

/-! ## 1. Pure Evaluator & Happy-Path Precondition -/

/-- Pure `SmallSubgroup` `accept` evaluator (omits `is_canonical` check). -/
def smallSubgroupAcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  if dh1 == List.replicate 32 0#8 then .error .invalidKeyAgreement
  else
    let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
    if dh2 == List.replicate 32 0#8 then .error .invalidKeyAgreement
    else
      let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
      if dh3 == List.replicate 32 0#8 then .error .invalidKeyAgreement
      else
        let secPre : Option (List (BitVec 8)) :=
          match ourOpkKp with
          | none => some (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3)
          | some opk =>
            let dh4 := (x25519Ref opk.privateKey.bytes theirEk.bytes).toList
            if dh4 == List.replicate 32 0#8 then none
            else some (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4)
        match secPre with
        | none => .error .invalidKeyAgreement
        | some pre =>
          match ctBs with
          | [] => .error .noKeyTypeIdentifier
          | b0 :: ctRest =>
            if b0 != 8#8 then .error (.badKeyType b0)
            else if (b0 :: ctRest).length != 1569 then
              .error (.badKeyLength (b0 :: ctRest).length)
            else if kpkSec.length != 3168 then
              .error (.badKeyLength kpkSec.length)
            else .ok (pqxdhDeriveKeys F (pre ++ kyberDecaps kpkSec ctRest))

/-- Happy-path domain for `small_subgroup_accept_ok` (`opk = none`, valid
DH1..DH3, valid 1569B Kyber ciphertext and 3168B secret key). -/
def SmallSubgroupHappyDom (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ourOpkKp = none ∧
  kpkSec.length = 3168 ∧
  ∃ ctRest : List (BitVec 8), ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568

/-! ## 2. Minimal Callee Environment (`SymId 0..9`) -/

/-- Callee environment for `smallSubgroupAcceptIR` (`SymId 0..9`). -/
def smallSubgroupCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) :
    VDec.IR.CalleeEnv :=
  calleeEnvOfList pl smallSubgroupAcceptMachCFG.symSigs [
    fun s => ∃ pa sa : Nat,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ (ptr : BitVec 64) (sz pa sa : Nat),
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
        (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat),
      s = abiCallSpecSret 2 0
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa),
    pqxdhMutDp kyberDecaps,
    fun s => ∃ (dq : Dfrac) (src : List (BitVec 8)), s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    fun _ => False,
    pqxdhMutEp F m,
    pqxdhMutXp F m,
    fun _ => False
  ]

private theorem smallSubgroupCallees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hnoVen : ∀ off, pl.veneerAt smallSubgroupAcceptAtom.id off = none)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr sz pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hagr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexp : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hext : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm)) :
    CalleeAbiEnv onExit smallSubgroupAcceptAtom pl ctx (pqxdhAcceptSubStack m)
      smallSubgroupAcceptMachCFG.symSigs (smallSubgroupCallees pl m F kyberDecaps)
      smallSubgroupAcceptMachCFG.sretSyms := by
  have hnv : ∀ {sym : TargetRef} (r : RelocSite),
      r ∈ smallSubgroupAcceptAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt smallSubgroupAcceptAtom.id r.offset = none :=
    fun r _ _ _ => hnoVen r.offset
  refine calleeAbiEnv_ofList fun i P hget => ?_
  match i with
  | 0 =>
    cases hget
    exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) rfl hnv
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [rdlAllocSpec, pqxdhAcceptSubStack]; omega, halloc pa sa⟩
  | 1 =>
    cases hget
    exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) rfl hnv
      fun _ ⟨ptr, sz, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega,
          hdealloc ptr sz pa sa⟩
  | 2 =>
    cases hget
    exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) rfl hnv
      fun _ hs => ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, pqxdhAcceptSubStack]; omega, hshim⟩
  | 3 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 3)
      (symName := privateKeyCalculateAgreementSym) rfl hnv
      fun _ ⟨sr, skp, pkp, dqS, dqP, sk, pk, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega,
          hagr sr skp pkp dqS dqP sk pk pa sa⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4)
      (symName := kyber1024DecapsulateSym) rfl hnv
      fun _ ⟨skP, ctP, outP, dqS, dqC, sk, ct, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [kyberDecapsTermCallSpec, pqxdhAcceptSubStack]; omega,
          hdecaps skP ctP outP dqS dqC sk ct⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi (symId := 5) (symName := "memcpy") rfl hnv
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, pqxdhAcceptSubStack]; omega, hmemcpy dq src⟩
  | 6 => cases hget; exact calleeEntryOk_data
  | 7 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 7)
      (calleeId := hkdfExpandMultiInfoAtom.id) (by decide) hnv
      fun _ ⟨hP, icP, iP, oP, dqH, dqC, dqI, prk, info, okmLen, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega,
          hexp hP icP iP oP dqH dqC dqI prk info okmLen pa sa⟩
  | 8 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 8)
      (calleeId := hkdfExtractAtom.id) (by decide) hnv
      fun _ ⟨oP, sP, iP, dqS, dqI, salt?, ikm, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega,
          hext oP sP iP dqS dqI salt? ikm pa sa⟩
  | 9 => cases hget; exact calleeEntryOk_data

private theorem smallSubgroupCallees_symAddr_9 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {m : MallocngIface onExit pl} {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)} :
    (smallSubgroupCallees pl m F kyberDecaps).symAddr 9 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId := by
  simp [smallSubgroupCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    smallSubgroupAcceptMachCFG, VDecCompact.CompactFn.machCFG,
    SmallSubgroupAcceptDecomp.smallSubgroupAcceptCompact,
    SmallSubgroupAcceptDecomp.smallSubgroupAcceptSymSigs,
    AtomSep.ObjLink.LinkPlacement.targetBase]

/-! ## 3. Flat Happy-Path Phases (`B38..B46`, `B37`, `B35`, `B11`) -/

section SsPhases

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {F : ShaCompress}
  {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
  {acceptRes : Except SignalProtocolError
    (List (BitVec 8) × ChainKey × List (BitVec 8))}
  {post tailPost : List Val → SepProp}

private abbrev SsReaches
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost (fun _ _ _ => False))
    (bid : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReachesExit smallSubgroupAcceptIR (smallSubgroupCallees pl m F kyberDecaps)
    e.ab post tailPost (fun _ _ _ => False) bid args P

private theorem ss_b38_to_ret
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost (fun _ _ _ => False))
    {R : SepProp} {secBuf : BitVec 64} {pa5 sa5 : Nat}
    {sec bufPad prk hmacBs : List (BitVec 8)}
    (hsecNe : secBuf ≠ 0#64)
    (hbufPad : bufPad.length = 63 - ([] : List (BitVec 8)).length % 64)
    (hprk : prk = hkdfExtractRawBytes F none sec)
    (hhmac : hmacBs = hmacSha256Bytes F prk [] bufPad)
    (heval_eq : acceptRes = .ok (pqxdhDeriveKeys F sec))
    (hret_ok : (ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
      m.Heap pa5 sa5 ∗ R) ⊢ tailPost []) :
    SsReaches e 38
      [.v128 (word128OfBytesLE hmacBs 32), .v128 (word128OfBytesLE hmacBs 0),
       .i64 96#64, .i64 e.sretPtr, .i64 192#64, .i64 secBuf]
      (ctx ∗
        PqxdhHmacStage (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId)
          (e.ab 0) hmacBs ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf 192 ∗
        m.Block secBuf 192 ∗ m.Heap pa5 sa5 ∗ R) := by
  subst hprk hhmac
  set prk := hkdfExtractRawBytes F none sec
  set hmacBs := hmacSha256Bytes F prk [] bufPad
  dsimp only [PqxdhHmacStage]
  ir_enter; ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hpack_hmac := pqxdh_pack_hmac144 F (e.ab 0 + 3192#64) prk bufPad
    (by have := e.hab_bnd; have := e.hab_mod16; bv_omega)
    (e.ab0_bnd 3192 144 (by decide)) hbufPad
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_hmac
  ir_sep_apply hpack_hmac
  have hzero96 := pqxdh_forget_zero96 (e.ab 0 + 4760#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hzero96
  ir_sep_apply hzero96
  ir_sep_apply (intro_ro_pqxdhInfo_atom e.hro362)
  ir_pure_left hinfoBnd
  ir_call (hkdfExpandMultiInfoSpec F (m.Heap pa5 sa5) (e.ab 0 + 3192#64)
    (e.ab 0 + 24#64) (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId)
    (e.ab 0 + 4760#64) .full .full .discarded prk pqxdhInfoBytes 96)
  · set okm := hkdfExpand F prk pqxdhInfoBytes 96
    have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
    ir_sep_apply (forget_u64 (e.ab 0 + 24#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId))
    ir_sep_apply (forget_u64 (e.ab 0 + 32#64) 46#64)
    ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
    have hfh9 := pqxdh_forget_hmac144_9 (e.ab 0 + 56#64) hmacBs
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfh9; ir_sep_apply hfh9
    have hfh6 := pqxdh_forget_hmacAt_split6 F (e.ab 0 + 3192#64) prk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfh6; ir_sep_apply hfh6
    ir_sep_rw [split_okm96 (e.ab 0 + 4760#64) okm hokm96]
    ir_sep_rw [split_sret104 e.sretPtr]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show (8 + 8 : Nat) = 16 from rfl]
    ir_steps; ir_enter; ir_steps
    ir_branch h192z
    · exfalso; revert h192z; decide
    · ir_enter; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_alloca_reclaim (e.ab 0) 4856
        [24, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2992,
         16, 16, 16, 16, 16, 16, 48, 1424, 16, 16, 16, 16, 16, 16]
      ir_call (freeBlockNoRefundSpec m.Heap m.Block secBuf 192 pa5 sa5 m.freeStackNeed)
      · ir_steps; ir_enter; ir_ret
        · ir_sep_apply (pack_sret_ok m.Block e.sretPtr F sec okm rfl e.hsret104)
          rw [← heval_eq]
          sep_rw [hret_ok]
          exact Entails.trans (by sep_cancel) e.hpost_of_tail
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide,
      by have := e.hab_bnd; have := e.hab_mod16; bv_omega,
      e.ab0_bnd 3192 144 (by decide), e.ab0_bnd 24 16 (by decide), hinfoBnd,
      by decide, e.ab0_bnd 4760 96 (by decide)⟩

private theorem ss_b37_to_ret
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost (fun _ _ _ => False))
    {R : SepProp} {secBuf ssBuf : BitVec 64} {pa5 sa5 : Nat}
    {secPre kBs cBs ss : List (BitVec 8)}
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hssNe : ssBuf ≠ 0#64) (hsecPre128 : secPre.length = 128)
    (hkLen : kBs.length = 3168) (hcLen : cBs.length = 1568) (hss32 : ss.length = 32)
    (heval_eq : acceptRes = .ok (pqxdhDeriveKeys F (secPre ++ ss)))
    (hret_ok : (ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
      m.Heap pa5 sa5 ∗ R) ⊢ tailPost []) :
    SsReaches e 37
      [.i64 ssBuf, .i64 secBuf, .i64 128#64, .i64 e.sretPtr, .i64 192#64]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full 128#64 ∗
        ptsTo (e.ab 0 + 24#64) .full kBs ∗ ptsTo (e.ab 0 + 3192#64) .full cBs ∗
        ptsTo (e.ab 0 + 4760#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
        ptsTo (e.ab 0 + 4776#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
        ptsToUninit (e.ab 0 + 4792#64) 64 ∗
        ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) ∗
        ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
        m.Block ssBuf 32 ∗ ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ m.Heap pa5 sa5 ∗ R) := by
  ir_enter
  ir_sep_apply (uninit_split (secBuf + 128#64) 16 48 (by decide))
  ir_sep_apply (uninit_split (secBuf + 144#64) 16 32 (by decide))
  simp only [BitVec.add_assoc]; ir_steps
  ir_sep_apply (pqxdh_forget_ss_pair ssBuf ss)
  ir_call (freeBlockNoRefundSpec m.Heap m.Block ssBuf 32 pa5 sa5 m.freeStackNeed)
  · ir_sep_apply (pqxdh_prep_hkdf_extract_stk (e.ab 0) kBs cBs ss hkLen hcLen)
    have hms := pqxdh_merge_sec_ss secBuf secPre ss (by omega) hss32
    simp only [hsecPre128] at hms; ir_sep_apply hms
    ir_steps; ir_undef uSalt
    ir_sep_apply (show ctx ⊢ ctx ∗ HkdfSaltMem 0#64 .full none by
      dsimp only [HkdfSaltMem]; sep_perm)
    ir_call (hkdfExtractSpec F (m.Heap pa5 sa5) (e.ab 0 + 24#64)
      0#64 secBuf .full .full none (secPre ++ ss))
    · set prk := hkdfExtractRawBytes F none (secPre ++ ss)
      have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none (secPre ++ ss)
      dsimp only [HmacSha256Own, HmacSha256At]
      ir_exists bufPad; ir_pure_left ⟨_, _, hbufPad⟩
      rw [show (e.ab 0 + 24#64) + 32#64 = e.ab 0 + 56#64 by bv_omega]
      set hmacBs := hmacSha256Bytes F prk [] bufPad
      have hhmac144 : hmacBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hbufPad
      ir_sep_rw [split_hmac144_9_single (e.ab 0 + 56#64) hmacBs hhmac144]
      ir_sep_apply (uninit_split (e.ab 0 + 3192#64) 144 1424 (by decide))
      ir_sep_rw [split_uninit144_9 (e.ab 0 + 3192#64)]
      ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) prk 32 hprk32)
      ir_sep_apply (uninit_split (e.ab 0 + 24#64) 16 16 (by decide))
      ir_sep_apply (forget_ptsTo secBuf (secPre ++ ss) 160
        (by rw [List.length_append, hsecPre128, hss32]))
      ir_sep_apply (uninit_merge secBuf 160 32 (by decide))
      ir_sep_apply (forget_u64 (e.ab 0) 192#64)
      ir_sep_apply (forget_u64 (e.ab 0 + 8#64) secBuf)
      ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 160#64)
      ir_sep_apply (uninit_merge (e.ab 0) 8 8 (by decide))
      ir_sep_apply (uninit_merge (e.ab 0) 16 8 (by decide))
      ir_steps; rw [smallSubgroupCallees_symAddr_9]
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc,
        show BitVec.zeroExtend 64 96#32 = 96#64 from rfl,
        show BitVec.zeroExtend 64 46#32 = 46#64 from rfl,
        show (16 + 8 : Nat) = 24 from rfl]
      exact IRReachesExit.conseq (by dsimp only [PqxdhHmacStage]; sep_frame)
        (ss_b38_to_ret e hsecNe hbufPad rfl rfl heval_eq hret_ok)
    · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact ⟨rfl, rfl, rfl, by rw [List.length_append, hsecPre128, hss32]; rfl,
        by have := e.hab_bnd; have := e.hab_mod16; bv_omega,
        e.ab0_bnd 24 176 (by decide),
        by rw [List.length_append, hsecPre128, hss32]; omega,
        by rw [List.length_append, hsecPre128, hss32]; omega⟩

private theorem ss_b35_to_ret
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost (fun _ _ _ => False))
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    {R : SepProp} {secBuf kpkSecPtr ctPtr : BitVec 64} {pa4 sa4 : Nat}
    {ctRest secPre : List (BitVec 8)}
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hkpk3168 : e.kpkSec.length = 3168) (hkSecBnd : kpkSecPtr.toNat + 3168 ≤ 2 ^ 64)
    (hct1568 : ctRest.length = 1568) (hctBnd : ctPtr.toNat + 1569 ≤ 2 ^ 64)
    (hsecPre128 : secPre.length = 128) (hterm : Kyber1024DecapsTerminates e.kpkSec)
    (hp32 : mallocPhysCost 32 ≤ pa4) (hs32 : mallocSlotsCost 32 ≤ sa4)
    (heval_ok : acceptRes = .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest)))
    (hret_ok : (ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
      ptsToU64 (e.paramsPtr + 0xd0#64) e.dqP kpkSecPtr ∗
      ptsTo kpkSecPtr e.dqP e.kpkSec ∗ ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
      m.Heap (pa4 - mallocPhysCost 32) (sa4 - mallocSlotsCost 32) ∗ R) ⊢ tailPost []) :
    SsReaches e 35
      [.i64 e.paramsPtr, .i64 ctPtr, .i64 128#64, .i64 secBuf, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 24#64) 4832 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
        ptsToU64 (e.paramsPtr + 0xd0#64) e.dqP kpkSecPtr ∗
        ptsTo kpkSecPtr e.dqP e.kpkSec ∗ ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
        m.Heap pa4 sa4 ∗ R) := by
  rcases hk_eq : e.kpkSec with _ | ⟨k0, kTail⟩
  · simp [hk_eq] at hkpk3168
  rcases hc_eq : ctRest with _ | ⟨c0, cTail⟩
  · simp [hc_eq] at hct1568
  have hkTail3167 : kTail.length = 3167 := by rw [hk_eq] at hkpk3168; simpa using hkpk3168
  have hcTail1567 : cTail.length = 1567 := by rw [hc_eq] at hct1568; simpa using hct1568
  have hspK := pqxdh_split_cons kpkSecPtr e.dqP k0 kTail (by omega)
  have hspC := pqxdh_split_cons2 ctPtr e.dqCt 8#8 c0 cTail (by omega)
  ir_enter; ir_sep_rw [hspK]; ir_sep_rw [hspC]
  ir_sep_rw [pqxdh_split_kpk_ct_stk (e.ab 0)]
  have hal24 : (e.ab 0 + 24#64).toNat % 16 = 0 := by
    have := e.hab_bnd; have := e.hab_mod16; bv_omega
  have hal3192 : (e.ab 0 + 3192#64).toNat % 16 = 0 := by
    have := e.hab_bnd; have := e.hab_mod16; bv_omega
  ir_steps
  rw [show (e.ab 0 + BitVec.ofInt 64 24) ||| 1#64 = e.ab 0 + 25#64 from by
    rw [show BitVec.ofInt 64 24 = 24#64 from rfl, orr_one_of_align16 _ hal24]; bv_omega]
  ir_call (memcpyUninitSpec e.dqP kTail)
  · ir_pure_left _; ir_steps
    rw [show (e.ab 0 + BitVec.ofInt 64 3192) ||| 1#64 = e.ab 0 + 3193#64 from by
      rw [show BitVec.ofInt 64 3192 = 3192#64 from rfl, orr_one_of_align16 _ hal3192]
      bv_omega]
    ir_call (memcpyUninitSpec e.dqCt cTail)
    · ir_pure_left _; ir_steps
      rw [show BitVec.truncate 8 (BitVec.zeroExtend 32 k0) = k0 by bv_omega,
          show BitVec.truncate 8 (BitVec.zeroExtend 32 c0) = c0 by bv_omega]
      have hmK := (pqxdh_split_cons (e.ab 0 + 24#64) .full k0 kTail (by omega)).symm
      have hmC := (pqxdh_split_cons (e.ab 0 + 3192#64) .full c0 cTail (by omega)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmK hmC
      ir_sep_rw [hmK]; ir_sep_rw [hmC]; ir_sep_rw [← hspK]; ir_sep_rw [← hspC]
      ir_call (abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
        (e.ab 0 + 24#64) (e.ab 0 + 3192#64) (e.ab 0 + 4760#64)
        .full .full (k0 :: kTail) (c0 :: cTail)))
      · set ss := kyberDecaps (k0 :: kTail) (c0 :: cTail)
        have hss32 : ss.length = 32 :=
          hdecapsLen _ _ (by simp [hkTail3167]) (by simp [hcTail1567])
        ir_call rustNoAllocShimSpec; ir_steps
        ir_call (rdlAllocSpec m.Heap m.Block pa4 sa4 m.mallocStackNeed) with ssBuf
        · ir_pure_left ⟨hssNe, _, _, _⟩; ir_steps
          ir_branch hssZ
          · exfalso; simp [hssNe] at hssZ
          · have hsp_ss : ptsTo (e.ab 0 + 4760#64) .full ss =
                (ptsTo (e.ab 0 + 4760#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
                  ptsTo (e.ab 0 + 4776#64) .full (leBytes128 (word128OfBytesLE ss 16))) := by
              rw [← leBytes128_pair_of_len32 hss32,
                  ptsTo_append (addr := e.ab 0 + 4760#64)
                    (by simp [AtomSep.Pure.leBytes128_length])]
              simp [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
            ir_enter; ir_sep_rw [hsp_ss]
            ir_sep_apply (show ptsToUninit ssBuf (BitVec.zeroExtend 64 32#32).toNat ⊢
                ptsToUninit ssBuf 16 ∗ ptsToUninit (ssBuf + 16#64) 16 by
              rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
              exact uninit_split ssBuf 16 16 (by decide))
            ir_steps
            ir_branch hls
            · exfalso; revert hls; decide
            · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
                show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
              exact IRReachesExit.conseq (by sep_frame)
                (ss_b37_to_ret e
                  (R := ptsToU64 (e.paramsPtr + 0xd0#64) e.dqP kpkSecPtr ∗
                    ptsTo kpkSecPtr e.dqP (k0 :: kTail) ∗
                    ptsTo ctPtr e.dqCt (8#8 :: c0 :: cTail) ∗ R)
                  hsecNe hsecBnd hssNe hsecPre128
                  (by simp [hkTail3167]) (by simp [hcTail1567]) hss32
                  (by rw [heval_ok, hk_eq, hc_eq])
                  (by rw [hk_eq, hc_eq] at hret_ok; exact Entails.trans (by sep_perm) hret_ok))
        · exact ⟨by decide, by decide, by decide, by decide, hp32, hs32⟩
      · exact ⟨_, _, _, _, _, _, _, rfl⟩
      · exact ⟨rfl, rfl, rfl, by simp [hkTail3167], by simp [hcTail1567],
          by rw [← hk_eq]; exact hterm,
          e.ab0_bnd 24 3168 (by decide), e.ab0_bnd 3192 1568 (by decide),
          e.ab0_bnd 4760 32 (by decide)⟩
    · exact ⟨by rw [hcTail1567]; rfl, e.ab0_bnd 3193 1567 (by decide), by bv_omega⟩
  · exact ⟨by rw [hkTail3167]; rfl, e.ab0_bnd 25 3167 (by decide), by bv_omega⟩

private theorem ss_b11_to_ret
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost (fun _ _ _ => False))
    (hopk : e.ourOpkKp = none)
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    {secBuf : BitVec 64} {ctRest pad6 : List (BitVec 8)} {pa3 sa3 : Nat}
    (hpar304 : e.paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hdh3f : (e.dh3 == List.replicate 32 0#8) = false)
    (hkpk3168 : e.kpkSec.length = 3168)
    (hctEq : e.ctBs = 8#8 :: ctRest) (hct1568 : ctRest.length = 1568)
    (hterm : Kyber1024DecapsTerminates e.kpkSec)
    (hp3_32 : mallocPhysCost 32 ≤ pa3) (hs3_32 : mallocSlotsCost 32 ≤ sa3)
    (hp4_32 : mallocPhysCost 32 ≤ pa3 - mallocPhysCost 32)
    (hs4_32 : mallocSlotsCost 32 ≤ sa3 - mallocSlotsCost 32)
    (heval_ok : acceptRes = .ok (pqxdhDeriveKeys F
      ((List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) ++
        kyberDecaps e.kpkSec ctRest)))
    (hret_ok : (ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
      e.paramsOwn ∗ e.ctBoxOwn ∗
      m.Heap (pa3 - mallocPhysCost 32 - mallocPhysCost 32)
        (sa3 - mallocSlotsCost 32 - mallocSlotsCost 32)) ⊢ tailPost []) :
    SsReaches e 11 [.i64 e.paramsPtr, .i64 96#64, .i64 secBuf, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full 96#64 ∗
        ptsToUninit (e.ab 0 + 24#64) 24 ∗ ptsToUninit (e.ab 0 + 48#64) 4808 ∗
        ptsToUninit e.sretPtr 104 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
        ptsToUninit (secBuf + 96#64) 96 ∗ m.Block secBuf 192 ∗
        e.unpackedParams pad6 ∗ e.ctBoxOwn ∗ m.Heap pa3 sa3) := by
  have hdh1_len : e.dh1.length = 32 := (x25519Ref _ _).toList_length
  have hdh2_len : e.dh2.length = 32 := (x25519Ref _ _).toList_length
  have hdh3_len : e.dh3.length = 32 := (x25519Ref _ _).toList_length
  dsimp only [PqxdhMutEnv.unpackedParams]
  ir_enter
  ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
    (e.ab 0 + 24#64) (e.paramsPtr + 0x60#64) (e.paramsPtr + 0xa0#64)
    e.dqP e.dqP e.ourSpkKp.privateKey e.theirEk pa3 sa3))
  · ir_sep_apply (open_curve_agree_ok hdh3f)
    ir_exists dh3Buf; ir_pure_left ⟨hdh3Ne, hdh3Bnd⟩; ir_steps
    ir_branch hne3
    · ir_enter; ir_steps
      ir_branch hhi3
      · exfalso; revert hhi3; decide
      · ir_enter; ir_steps
        ir_branch hdh3z
        · exfalso; revert hdh3z; decide
        · ir_enter
          ir_sep_apply (uninit_split (secBuf + 96#64) 32 64 (by decide))
          simp only [BitVec.add_assoc]
          ir_call (memcpyUninitSpec .full e.dh3)
          · ir_pure_left _; ir_steps
            ir_sep_apply (forget_ptsTo dh3Buf e.dh3 32 hdh3_len)
            set pa4 := pa3 - mallocPhysCost 32
            set sa4 := sa3 - mallocSlotsCost 32
            ir_call (freeBlockNoRefundSpec m.Heap m.Block dh3Buf 32 pa4 sa4 m.freeStackNeed)
            · rw [hopk]; dsimp only [OptKeyPairAt]
              ir_exists opkPad; ir_pure_left ⟨_, hopkPad⟩; ir_steps
              ir_branch hopkEq
              · exfalso; revert hopkEq; decide
              · ir_enter; ir_steps
                have hmerge3 : (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
                    ptsTo (secBuf + 96#64) .full e.dh3) ⊢
                    ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) := by
                  rw [show (96#64 : BitVec 64) =
                        BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2).length by
                      simp [hdh1_len, hdh2_len]]
                  exact merge_sec_32 secBuf (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) e.dh3
                    (by simp [hdh1_len, hdh2_len]) hdh3_len
                ir_sep_apply hmerge3
                set secPre := List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3
                have hsecPre128 : secPre.length = 128 := by simp [secPre, hdh1_len, hdh2_len, hdh3_len]
                ir_sep_apply (pqxdh_forget_dh_slot (e.ab 0) dh3Buf)
                ir_sep_apply (uninit_merge_off (e.ab 0) 24 24 4808 (by decide))
                -- B31..B34: CT header & kpkSec len checks (keep kpkPub packed!)
                dsimp only [KemKeyPairOwn]; ir_pure_left ⟨hkp32, hek1568, _⟩
                have hboxS := open_rust_box_nz (mBlock := m.Block)
                  (boxPtr := (e.paramsPtr + 0xc0#64) + 16#64) (dq := e.dqP) hkpk3168 (by decide)
                ir_sep_apply hboxS
                ir_exists kpkSecPtr; ir_pure_left ⟨hkSecBox16, hkSecLt, hkSecNe, hkSecBnd⟩
                simp only [BitVec.add_assoc] at hkSecBox16 ⊢
                have hctLen : e.ctBs.length = 1569 := by rw [hctEq, List.length_cons, hct1568]
                dsimp only [PqxdhMutEnv.ctBoxOwn]
                ir_sep_apply (open_rust_box_nz (mBlock := m.Block) (boxPtr := e.ctBoxPtr)
                  (dq := e.dqCt) hctLen (by decide))
                ir_exists ctPtr; ir_pure_left ⟨hctBox16, hctLt63, hctNe, hctBnd⟩
                rw [hctEq]
                ir_enter; ir_steps
                ir_branch hctZ
                · exfalso; revert hctZ; decide
                · ir_enter
                  have hctHd := pqxdh_split_cons ctPtr e.dqCt 8#8 ctRest (by omega)
                  ir_sep_rw [hctHd]; ir_steps
                  ir_branch htypeNe
                  · exfalso; revert htypeNe; decide
                  · ir_enter; ir_steps
                    ir_branch hlenNe
                    · exfalso; revert hlenNe; decide
                    · ir_enter; ir_steps
                      ir_branch hkpkNe
                      · exfalso; revert hkpkNe; decide
                      · ir_sep_rw [← hctHd]
                        refine IRReachesExit.conseq (by sep_frame)
                          (ss_b35_to_ret e hdecapsLen
                            (R := PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
                              PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk ∗
                              PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
                              PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey ∗
                              PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
                              PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
                              RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
                              ptsToU64 (e.paramsPtr + 0xd8#64) e.dqP 3168#64 ∗
                              (if e.dqP = .full then m.Block kpkSecPtr 3168 else emp) ∗
                              ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
                              ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 0#8 ∗
                              ptsTo (e.paramsPtr + 0xe9#64) e.dqP opkPad ∗
                              ptsToU8 (e.paramsPtr + 0x129#64) e.dqP
                                (if e.selfSess then 1#8 else 0#8) ∗
                              ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
                              ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
                              ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
                              (if e.dqCt = .full then m.Block ctPtr 1569 else emp))
                            hsecNe hsecBnd hkpk3168 hkSecBnd hct1568 hctBnd
                            hsecPre128 hterm hp4_32 hs4_32 heval_ok ?_)
                        have hboxSec := pqxdh_repack_box m.Block (e.paramsPtr + 0xd0#64)
                          kpkSecPtr e.dqP e.kpkSec hkSecBox16 (by omega) hkSecNe (by omega) (by omega)
                        simp only [BitVec.add_assoc, BitVec.reduceAdd, hkpk3168] at hboxSec
                        have hkem := pqxdh_repack_kem m.Block (e.paramsPtr + 0xc0#64) e.dqP
                          e.kpkPub e.kpkSec hkp32 hek1568 hkpk3168
                        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkem
                        have hboxCt : (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
                            ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
                            ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
                            (if e.dqCt = .full then m.Block ctPtr 1569 else emp)) ⊢
                            e.ctBoxOwn := by
                          dsimp only [PqxdhMutEnv.ctBoxOwn]; rw [hctEq]
                          simpa only [List.length_cons, hct1568] using
                            pqxdh_repack_box m.Block e.ctBoxPtr ctPtr e.dqCt (8#8 :: ctRest)
                              hctBox16 (by simp [hct1568]) hctNe (by simp [hct1568]; omega) (by simp)
                        have hopt := pqxdh_repack_opt_none e.paramsPtr e.dqP opkPad hpar304 hopkPad
                        rw [← hopk] at hopt
                        have hpar := e.repack_unpacked hpar304 hpad6
                        sep_rw [hboxSec, hkem, hboxCt, hopt, hpar]
                        exact Entails.trans (by sep_perm) hret_ok
          · exact ⟨by rw [hdh3_len]; rfl, by bv_omega, by simpa using hdh3Bnd⟩
    · exfalso; revert hne3; decide
  · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hp3_32, hs3_32⟩

end SsPhases

/-! ## 4. Main Happy-Path `AbiCallOk` Theorem -/

/-- Straight-line happy-path `AbiCallOk` for `Historical/SmallSubgroup`
`smallSubgroupAcceptAtom` (`B0 → B1..B4 → B6..B9 → B11..B40 → B46`). -/
theorem small_subgroup_accept_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hcode : ctx ⊢ CodeAtomLoaded smallSubgroupAcceptAtom pl)
    (hnoVen : ∀ off, pl.veneerAt smallSubgroupAcceptAtom.id off = none)
    (hro362 : ctx ⊢ RODataAtomLoaded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr sz pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hagr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr
          dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexp : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hext : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hhappy : SmallSubgroupHappyDom ourIdSk ourSpkKp theirIk theirEk
      kpkSec ctBs ourOpkKp) :
    AbiCallOk onExit (pl.atomAddr smallSubgroupAcceptAtom.id) ctx
      (pqxdhAcceptSpecOf true
        (smallSubgroupAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
          kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail
        pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  rcases hhappy with ⟨hdh1f, hdh2f, hdh3f, rfl, hkpk3168, ctRest, hctEq, hct1568⟩
  have hcallees := smallSubgroupCallees_ok m F kyberDecaps hnoVen halloc hdealloc
    hshim hagr hdecaps hmemcpy hexp hext
  refine pqxdh_lift_accept_ok smallSubgroupAcceptAtom smallSubgroupAcceptMachCFG
    smallSubgroupAcceptHints smallSubgroupAcceptIR
    (smallSubgroupCallees pl m F kyberDecaps) F kyberDecaps true
    sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
    kpkPub kpkSec ctBs none selfSess physAvail slotsAvail 192 (Or.inl rfl)
    hcode hro362 smallSubgroupAccept_decompiled smallSubgroupAccept_all64
    rfl rfl rfl rfl hcallees ?_
  intro ab hab_bnd hab_mod16 hsretAl hsret104 hterm_imp hpa0 hsa0 ps pTail pPost hret_any env
  have hterm := hterm_imp rfl
  set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  set dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
  have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
  have hdh2_len : dh2.length = 32 := (x25519Ref _ _).toList_length
  have heval_ok : smallSubgroupAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk
      theirEk kpkSec ctBs none =
      .ok (pqxdhDeriveKeys F
        ((List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++
          kyberDecaps kpkSec ctRest)) := by
    unfold smallSubgroupAcceptEval; dsimp only
    rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList =
          dh1 from rfl, hdh1f,
        show (x25519Ref ourIdSk.bytes theirEk.bytes).toList = dh2 from rfl,
        hdh2f, hdh3f, hctEq]
    simp [hct1568, hkpk3168]
  -- B0: alloc(192, 1)
  ir_enter
  ir_sep_apply (uninit_split (ab 0) 760 4096 (by decide))
  ir_sep_apply (uninit_split (ab 0 + 760#64) 8 4088 (by decide))
  ir_steps
  ir_sep_apply (forget_u64 (ab 0 + 760#64) 0#64)
  ir_sep_apply (uninit_merge (ab 0 + 760#64) 8 4088 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 760 4096 (by decide))
  ir_call rustNoAllocShimSpec; ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) with secBuf
  · ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩; ir_steps
    ir_branch hsecZ
    · exfalso; simp [hsecNe] at hsecZ
    · -- B1..B4: 0xFF*32 + DH1
      set pa1 := physAvail - mallocPhysCost 192
      set sa1 := slotsAvail - mallocSlotsCost 192
      ir_enter
      ir_sep_apply (uninit_split (ab 0) 8 4848 (by decide))
      ir_sep_apply (uninit_split (ab 0 + 8#64) 8 4840 (by decide))
      ir_sep_apply (uninit_split (ab 0 + 16#64) 8 4832 (by decide))
      ir_sep_apply (uninit_split (ab 0 + 24#64) 24 4808 (by decide))
      ir_sep_apply (uninit_split secBuf 16 176 (by decide))
      ir_sep_apply (uninit_split (secBuf + 16#64) 16 160 (by decide))
      dsimp only [PqxdhMutEnv.paramsOwn, env, RecipientParamsOwn]
      ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
      dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
      ir_pure_left _; ir_pure_left _
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps
      ir_sep_apply (pack_ff32 secBuf)
      have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by unfold pqxdhAcceptPhysNeed at hpa0; omega
      have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by unfold pqxdhAcceptSlotsNeed at hsa0; omega
      ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
        (ab 0 + 24#64) (paramsPtr + 0x60#64) (paramsPtr + 0x80#64)
        dqP dqP ourSpkKp.privateKey theirIk.publicKey pa1 sa1))
      · ir_sep_apply (open_curve_agree_ok hdh1f)
        ir_exists dh1Buf; ir_pure_left ⟨hdh1Ne, hdh1Bnd⟩; ir_steps
        ir_branch heq1
        · exfalso; revert heq1; decide
        · ir_enter; ir_steps
          ir_branch hcs1
          · exfalso; revert hcs1; decide
          · ir_enter; ir_steps
            ir_branch hdh1z
            · exfalso; revert hdh1z; decide
            · ir_enter
              ir_sep_apply (uninit_split (secBuf + 32#64) 32 128 (by decide))
              simp only [BitVec.add_assoc]
              ir_call (memcpyUninitSpec .full dh1)
              · ir_pure_left _; ir_steps
                ir_sep_apply (forget_ptsTo dh1Buf dh1 32 hdh1_len)
                set pa2 := pa1 - mallocPhysCost 32
                set sa2 := sa1 - mallocSlotsCost 32
                ir_call (freeBlockNoRefundSpec m.Heap m.Block dh1Buf 32 pa2 sa2 m.freeStackNeed)
                · -- B6..B9: DH2 → B11
                  ir_steps
                  ir_sep_apply (merge_sec_32 secBuf (List.replicate 32 0xff#8) dh1 (by decide) hdh1_len)
                  ir_sep_apply (pqxdh_forget_dh_slot (ab 0) dh1Buf)
                  have hpa2_32 : mallocPhysCost 32 ≤ pa2 := by unfold pqxdhAcceptPhysNeed at hpa0; omega
                  have hsa2_32 : mallocSlotsCost 32 ≤ sa2 := by unfold pqxdhAcceptSlotsNeed at hsa0; omega
                  ir_enter
                  ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
                    (ab 0 + 24#64) (paramsPtr + 0x20#64) (paramsPtr + 0xa0#64)
                    dqP dqP ourIdSk theirEk pa2 sa2))
                  · ir_sep_apply (open_curve_agree_ok hdh2f)
                    ir_exists dh2Buf; ir_pure_left ⟨hdh2Ne, hdh2Bnd⟩; ir_steps
                    ir_branch heq2
                    · exfalso; revert heq2; decide
                    · ir_enter; ir_steps
                      ir_branch hhi2
                      · exfalso; revert hhi2; decide
                      · ir_enter; ir_steps
                        ir_branch hdh2z
                        · exfalso; revert hdh2z; decide
                        · ir_enter
                          ir_sep_apply (uninit_split (secBuf + 64#64) 32 96 (by decide))
                          simp only [BitVec.add_assoc]
                          ir_call (memcpyUninitSpec .full dh2)
                          · ir_pure_left _; ir_steps
                            ir_sep_apply (forget_ptsTo dh2Buf dh2 32 hdh2_len)
                            set pa3 := pa2 - mallocPhysCost 32
                            set sa3 := sa2 - mallocSlotsCost 32
                            ir_call (freeBlockNoRefundSpec m.Heap m.Block dh2Buf 32
                              pa3 sa3 m.freeStackNeed)
                            · ir_steps
                              have hmerge2 :
                                  (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1) ∗
                                    ptsTo (secBuf + (BitVec.zeroExtend 64 32#32 + 32#64)) .full dh2) ⊢
                                  ptsTo secBuf .full ((List.replicate 32 0xff#8 ++ dh1) ++ dh2) := by
                                rw [show (BitVec.zeroExtend 64 32#32 : BitVec 64) + 32#64 =
                                      BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ dh1).length by
                                    simp [hdh1_len]]
                                exact merge_sec_32 secBuf (List.replicate 32 0xff#8 ++ dh1)
                                  dh2 (by simp [hdh1_len]) hdh2_len
                              ir_sep_apply hmerge2
                              ir_sep_apply (pqxdh_forget_dh_slot (ab 0) dh2Buf)
                              simp only [show BitVec.zeroExtend 64 192#32 = 192#64 from rfl]
                              exact IRReachesExit.conseq
                                (by dsimp only [PqxdhMutEnv.unpackedParams, PqxdhMutEnv.ctBoxOwn, env]
                                    sep_frame)
                                (ss_b11_to_ret env rfl hdecapsLen hpar304 hpad6 hsecNe
                                  (by simpa using hsecBnd) hdh3f hkpk3168 hctEq hct1568 hterm
                                  (by dsimp only [pa3, pa2, pa1]; unfold pqxdhAcceptPhysNeed at hpa0; omega)
                                  (by dsimp only [sa3, sa2, sa1]; unfold pqxdhAcceptSlotsNeed at hsa0; omega)
                                  (by dsimp only [pa3, pa2, pa1]; unfold pqxdhAcceptPhysNeed at hpa0; omega)
                                  (by dsimp only [sa3, sa2, sa1]; unfold pqxdhAcceptSlotsNeed at hsa0; omega)
                                  heval_ok
                                  (hret_any _ _
                                    (by dsimp only [pa3, pa2, pa1]; unfold pqxdhAcceptPhysNeed at hpa0 ⊢; omega)
                                    (by dsimp only [sa3, sa2, sa1]; unfold pqxdhAcceptSlotsNeed at hsa0 ⊢; omega)))
                          · exact ⟨by rw [hdh2_len]; rfl, by bv_omega, by simpa using hdh2Bnd⟩
                  · exact ⟨rfl, rfl, rfl, env.ab0_bnd 24 24 (by decide), hpa2_32, hsa2_32⟩
              · exact ⟨by rw [hdh1_len]; rfl, by bv_omega, by simpa using hdh1Bnd⟩
      · exact ⟨rfl, rfl, rfl, env.ab0_bnd 24 24 (by decide), hpa1_32, hsa1_32⟩
  · exact ⟨by decide, by decide, by decide, by decide,
      by rw [show (BitVec.zeroExtend 64 192#32).toNat = 192 from rfl]
         unfold pqxdhAcceptPhysNeed at hpa0; omega,
      by rw [show (BitVec.zeroExtend 64 192#32).toNat = 192 from rfl]
         unfold pqxdhAcceptSlotsNeed at hsa0; omega⟩

end BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
