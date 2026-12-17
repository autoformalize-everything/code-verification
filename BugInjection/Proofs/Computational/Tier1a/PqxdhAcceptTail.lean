/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.Ergonomics
public import ProofLib.VDec.Lift.AbiBridge
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.AllocGrow
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import GeneratedLean.ProtocolAtoms
public import GeneratedLean.VDec.PqxdhAcceptDecomp
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.VDecPatch
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
public import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Reusable `<Pqxdh as Handshake>::accept` Tail, DH2/DH3 Stage & Shared Helpers

Context-minimal (zero `ProtocolPlacementCore` / `Protocol*Ctx`) callee
environment, shared separation-logic and VDec ABI helpers, `PqxdhMutEnv`
parameterized by arbitrary `acceptRes` and `secCap ∈ {192, 160}`, unified
`pqxdh_lift_accept_ok`, shared error/dealloc/CT/HKDF blocks (`B6`, `B15`, `B32`,
`B37..B46`, `B57..B60`), and shared `B9..B30` (`DH2`/`DH3`) over `pqxdhNo31IR`,
reused by `Bug02Accept`, `Bug03And31Accept`, and `SmallSubgroupAccept`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  StackBelow bupd_frame_r bupd_mono bupd_sepConj emp emp_sepConj pers_dup ptsTo
  ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsToUninit_zero
  ptsTo_append ptsTo_uninit_of_full pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_elim_left sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded RelocSite
  TargetRef roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.VDecPatch (
  deadBlock irReachesExit_map_fn termSuccs
)
open CryptoGames.HKDF (hkdf hkdfExpand hkdfExtract)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.PqxdhAcceptDecomp (
  pqxdhAcceptHints pqxdhAcceptIR pqxdhAcceptMachCFG
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn vecAppendElementsAtom vecAppendElementsSpec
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
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt
  PrivateKeyAt PublicKeyAt RustBoxSliceOwn RustVecU8Own SignalProtocolErrorOwn
  SignalProtocolErrorValOwn SpeMatchesModel SpeRuntimeVal isSpeCopyTag
  speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
  publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  HandshakeKeysAt OptKeyPairAt RecipientParamsOwn hkdfExpand_96_length
  pqxdhDeriveKeys pqxdhInfoBytes publicKeyIsCanonicalSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn leBytes128_pair_of_len32 split_bytes96
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  forget_ptsTo forget_u64 malloc28_le_pqxdhAcceptNeed orr_one_of_align16
  pack_pqxdh_copy_err pqxdhAcceptCallees pqxdhAcceptCallees_symAddr_11
  pqxdhAcceptCallees_symAddr_12 pqxdhAcceptCallees_symAddr_13
  split_dh_err_pad15 split_sret104_copy_err split_sret104_ct_err
  split_sret104_not_can trunc32_and_ff_of_head3 uninit_merge uninit_merge_off
  uninit_split
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open VDec.IR (
  AllocaId BasicBlock CalleeEnv IRCallSpec IRFn IRReachesExit Val
)
open VDec.Lift (
  CalleeAbiEnv FnHints FnMachCFG abiCallSpec abiCallSpecSret
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data checkFnDecompiled
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VerifiedLibraries.Common (edSmul fpInv recoverXEven)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Parameterized Pre-Decaps & Eval for `Bug03` / `Bug31` -/

/-- Pre-decapsulation predicate parameterized by `checkIk` (`Bug03`: checks
`theirIk` instead of `theirEk`) and `dh4Ik` (`Bug31`: uses `theirIk` instead
of `theirEk` in DH4). -/
def pqxdhPatchPreDecapsOk (checkIk dh4Ik : Bool)
    (_ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Bool :=
  let canPk := if checkIk then theirIk.publicKey else theirEk
  let dh4Pk := if dh4Ik then theirIk.publicKey else theirEk
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
  let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
  let z32 := List.replicate 32 0#8
  let dh4Ok := match ourOpkKp with
    | none => true
    | some opk => (x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList != z32
  publicKeyIsCanonicalPure canPk &&
  (dh1 != z32) && (dh2 != z32) && (dh3 != z32) && dh4Ok &&
  (ctBs.head? == some 8#8) && (ctBs.length == 1569)

/-- Pure `<Pqxdh as Handshake>::accept` evaluator parameterized by `checkIk`
(`Bug03`) and `dh4Ik` (`Bug31`). -/
def pqxdhPatchAcceptEval (checkIk dh4Ik : Bool) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let canPk := if checkIk then theirIk.publicKey else theirEk
  let dh4Pk := if dh4Ik then theirIk.publicKey else theirEk
  if !publicKeyIsCanonicalPure canPk then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
    let z32 := List.replicate 32 0#8
    let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
    if dh1 == z32 then .error .invalidKeyAgreement
    else
      let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
      if dh2 == z32 then .error .invalidKeyAgreement
      else
        let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
        if dh3 == z32 then .error .invalidKeyAgreement
        else
          let base := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
          let secPre? : Option (List (BitVec 8)) := match ourOpkKp with
            | none => some base
            | some opk =>
              let dh4 := (x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList
              if dh4 == z32 then none else some (base ++ dh4)
          match secPre? with
          | none => .error .invalidKeyAgreement
          | some secPre =>
            match ctBs with
            | [] => .error .noKeyTypeIdentifier
            | b0 :: ctRest =>
              if b0 != 8#8 then .error (.badKeyType b0)
              else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
              else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest))

/-! ## 2. Shared VDec ABI, Callee & Separation-Logic Helpers -/

theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit addr ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ctx ∗ spec.pre rb
        post := spec.post }) :
    AbiCallOk onExit addr ctx spec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.mono_pre ?_ (h rb spec.stackNeed hsp (Nat.le_refl _))
  refine Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb) ⊢
      (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb)
    (by dsimp only; sep_perm)

theorem irReachesCore_of_exitFalse {fn : IRFn}
    {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {bid : Nat} {args : List Val} {P : SepProp}
    (h : IRReachesExit fn callees ab post tailPost (fun _ _ _ => False)
      bid args P) :
    VDec.IR.IRReachesCore fn callees ab post tailPost bid args P := by
  induction h with
  | exit_hook hfalse => exact False.elim hfalse
  | conseq hpre _ ih => exact .conseq hpre ih
  | bupd hupd _ ih => exact .bupd hupd ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hblk hwp _ ih => exact .step_block hblk hwp ih

/-- Decapsulation callee predicate (`symId = 5`). -/
abbrev pqxdhMutDp
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) :
    IRCallSpec → Prop :=
  fun s => ∃ (skPtr ctPtr outPtr : BitVec 64) (dqSk dqCt : Dfrac)
      (sk ct : List (BitVec 8)),
    s = abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
      skPtr ctPtr outPtr dqSk dqCt sk ct)

/-- HKDF `expand_multi_info` callee predicate (`symId = 8`). -/
abbrev pqxdhMutEp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : IRCallSpec → Prop :=
  fun s => ∃ (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
      (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8))
      (okmLen pa sa : Nat),
    s = abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap pa sa)
      hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen)

/-- HKDF `extract` callee predicate (`symId = 9`). -/
abbrev pqxdhMutXp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : IRCallSpec → Prop :=
  fun s => ∃ (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
      (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) (pa sa : Nat),
    s = abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap pa sa)
      outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm)

/-- Context-minimal `CalleeAbiEnv` proof for ANY `CodeAtom` whose reloc table
matches `pqxdhAcceptMachCFG.symSigs` (zero `ProtocolPlacementCore` /
`Protocol*Ctx` dependencies). -/
theorem pqxdh_make_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hnoVen : ∀ off, pl.veneerAt atom.id off = none)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (hnoAlloc :
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hagree : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk
          sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexpand : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hextract : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (happend : ∀ selfPtr otherPtr dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfPtr otherPtr dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))) :
    CalleeAbiEnv onExit atom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs
      (pqxdhAcceptCallees pl m (pqxdhMutDp kyberDecaps) (pqxdhMutEp F m)
        (pqxdhMutXp F m))
      pqxdhAcceptMachCFG.sretSyms := by
  have hnv : ∀ {sym : TargetRef} (r : RelocSite),
      r ∈ atom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt atom.id r.offset = none :=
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
      fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega,
          hdealloc ptr req pa sa⟩
  | 2 =>
    cases hget
    exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) rfl hnv
      fun _ hs => ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, pqxdhAcceptSubStack]; omega,
        hnoAlloc⟩
  | 3 =>
    cases hget
    exact calleeEntryOk_abi (symId := 3) (symName := publicKeyIsCanonicalSym) rfl hnv
      fun _ ⟨pkPtr, dq, pk, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [publicKeyIsCanonicalSpec, pqxdhAcceptSubStack]; omega,
          hcanon pkPtr dq pk⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4)
      (symName := privateKeyCalculateAgreementSym) rfl hnv
      fun _ ⟨sr, skP, pkP, dqS, dqP, sk, pk, pa, sa, hs⟩ =>
        ⟨_, hs, {},
          by dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega,
          hagree sr skP pkP dqS dqP sk pk pa sa⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 5)
      (symName := kyber1024DecapsulateSym) rfl hnv
      fun _ ⟨skP, ctP, outP, dqS, dqC, sk, ct, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [kyberDecapsTermCallSpec, pqxdhAcceptSubStack]; omega,
          hdecaps skP ctP outP dqS dqC sk ct⟩
  | 6 =>
    cases hget
    exact calleeEntryOk_abi (symId := 6) (symName := "memcpy") rfl hnv
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, pqxdhAcceptSubStack]; omega, hmemcpy dq src⟩
  | 7 => cases hget; exact calleeEntryOk_data
  | 8 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 8)
      (calleeId := hkdfExpandMultiInfoAtom.id) (by decide) hnv
      fun _ ⟨hP, icP, iP, oP, dqH, dqC, dqI, prk, info, okmLen, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega,
          hexpand hP icP iP oP dqH dqC dqI prk info okmLen pa sa⟩
  | 9 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 9)
      (calleeId := hkdfExtractAtom.id) (by decide) hnv
      fun _ ⟨oP, sP, iP, dqS, dqI, salt?, ikm, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega,
          hextract oP sP iP dqS dqI salt? ikm pa sa⟩
  | 10 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 10)
      (calleeId := vecAppendElementsAtom.id) rfl hnv
      fun _ ⟨sP, oP, dq, cap, bs, other, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
            dsimp only [vecAppendElementsSpec, pqxdhAcceptSubStack]
            change 48 + (112 + max m.mallocStackNeed (max 64 m.reallocStackNeed)) ≤ _
            omega,
          happend sP oP dq cap bs other pa sa⟩
  | 11 => cases hget; exact calleeEntryOk_data
  | 12 => cases hget; exact calleeEntryOk_data
  | 13 => cases hget; exact calleeEntryOk_data

/-! ### `.rodata`, Byte-Chunk, Stack-Reclaim & Layout Helpers -/

private theorem roData_loaded_extract (pl : LinkPlacement) (a : ObjDataAtom)
    (n : Nat) (hsz : a.size = n) (hnr : a.relocs = []) (hbl : a.bytes.length = a.size) :
    RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + n ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a.id) .discarded a.bytes := by
  have hp : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + n ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl) (by
      rw [← sepConj_emp ⌜_⌝]
      exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
        rw [pure_eq_emp (by omega)]; exact Entails.rfl)
  exact Entails.trans (AtomSep.assert_pure_left hp)
    (sepConj_mono_right _ (roDataAtomLoaded_noRelocs hnr hbl))

private theorem intro_ro_invalidBaseKey_atoms {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64 ∧
        (pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id)
          .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
          cst16_off4d0Atom.bytes) := by
  have hb1 := roData_loaded_extract pl lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom 28 rfl rfl rfl
  have hb2 := roData_loaded_extract pl cst16_off4d0Atom 16 rfl rfl rfl
  have h12 := Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono (Entails.trans hro400 hb1) (Entails.trans hro4d0 hb2))
  refine Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans h12 ?_))
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun h1 => ?_
  rw [AtomSep.sepConj_comm (ptsTo _ _ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun h2 => ?_
  exact pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_perm)

theorem intro_ro_pqxdhInfo_atom {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          .discarded pqxdhInfoBytes) := by
  have hb := roData_loaded_extract pl lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom 46 rfl rfl rfl
  rw [show lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.bytes = pqxdhInfoBytes by decide] at hb
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro362 hb))

private theorem bupd_sep_cons {P P' Q Q' : SepProp}
    (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') : (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)

theorem split_hmac144_9_single (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
        ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
        ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
        ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) := by
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  simp only [List.append_assoc]
  repeat (rw [ptsTo_append (by simp [hl16]), hl16])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_uninit144_9 (addr : BitVec 64) :
    ptsToUninit addr 144 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗
        ptsToUninit (addr + 32#64) 16 ∗ ptsToUninit (addr + 48#64) 16 ∗
        ptsToUninit (addr + 64#64) 16 ∗ ptsToUninit (addr + 80#64) 16 ∗
        ptsToUninit (addr + 96#64) 16 ∗ ptsToUninit (addr + 112#64) 16 ∗
        ptsToUninit (addr + 128#64) 16) := by
  rw [ptsToUninit_add (m := 16) (n := 128) (by decide),
      ptsToUninit_add (m := 16) (n := 112) (by decide),
      ptsToUninit_add (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide),
      ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide),
      ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_sret104 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 16 ∗
        ptsToUninit (sretPtr + 20#64) 16 ∗ ptsToUninit (sretPtr + 36#64) 16 ∗
        ptsToUninit (sretPtr + 52#64) 16 ∗ ptsToUninit (sretPtr + 68#64) 16 ∗
        ptsToUninit (sretPtr + 84#64) 16 ∗ ptsToUninit (sretPtr + 100#64) 4) := by
  rw [ptsToUninit_add (m := 4) (n := 100) (by decide),
      ptsToUninit_add (m := 16) (n := 84) (by decide),
      ptsToUninit_add (m := 16) (n := 68) (by decide),
      ptsToUninit_add (m := 16) (n := 52) (by decide),
      ptsToUninit_add (m := 16) (n := 36) (by decide),
      ptsToUninit_add (m := 16) (n := 20) (by decide),
      ptsToUninit_add (m := 16) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8))
    (hokm96 : okm.length = 96) :
    ptsTo addr .full okm =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (addr + 16#64) .full
          (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (addr + 32#64) .full
          (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (addr + 48#64) .full
          (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (addr + 64#64) .full
          (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (addr + 80#64) .full
          (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  conv_lhs =>
    rw [split_bytes96 okm hokm96, List.append_assoc,
        ptsTo_append (bs1 := okm.take 32)
          (by rw [hrk32, List.length_append, hck32, hpqr32]; decide), hrk32,
        ptsTo_append (bs1 := (okm.drop 32).take 32)
          (by rw [hck32, hpqr32]; decide), hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hck32,
        ← leBytes128_pair_of_len32 hpqr32,
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE (okm.take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc,
      BitVec.reduceAdd, sepConj_assoc]

theorem pack_sret_ok (mBlock : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (F : ShaCompress) (sec okm : List (BitVec 8))
    (hokm : okm = hkdfExpand F (hkdfExtract F none sec) pqxdhInfoBytes 96)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full
        (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (sretPtr + 20#64) .full
        (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (sretPtr + 36#64) .full
        (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (sretPtr + 52#64) .full
        (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsTo (sretPtr + 68#64) .full
        (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (sretPtr + 84#64) .full
        (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsToU32 (sretPtr + 100#64) .full 0#32) ⊢
    PqxdhAcceptResultOwn mBlock sretPtr .full (.ok (pqxdhDeriveKeys F sec)) := by
  have hokm96 : okm.length = 96 := by
    rw [hokm]; exact hkdfExpand_96_length F _ pqxdhInfoBytes
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  unfold pqxdhDeriveKeys; dsimp only
  rw [show hkdf F none sec pqxdhInfoBytes 96 = okm from hokm.symm]
  conv =>
    rhs
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    rw [pure_eq_emp hsret104, emp_sepConj,
        pure_eq_emp ⟨by bv_omega, hrk32, hpqr32⟩, emp_sepConj,
        pure_eq_emp (by bv_omega : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64),
        emp_sepConj, keyToBytes32_bytesToKey32 hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hpqr32,
        ← leBytes128_pair_of_len32 hck32,
        ptsTo_append (addr := sretPtr + 4#64) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x20#64)
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x40#64)
          (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc,
      BitVec.reduceAdd, sepConj_assoc]
  exact Entails.rfl

theorem pack_ff32 (secBuf : BitVec 64) :
    (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full
        (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ⊢
    ptsTo secBuf .full (List.replicate 32 0xff#8) := by
  have h16 : leBytes128 0xffffffffffffffffffffffffffffffff#128 =
      List.replicate 16 0xff#8 := by decide
  have h32 : List.replicate 32 (0xff#8 : BitVec 8) =
      List.replicate 16 0xff#8 ++ List.replicate 16 0xff#8 := by decide
  rw [h16, h32, ptsTo_append (by decide), List.length_replicate]; exact Entails.rfl

theorem forget_ff32 (secBuf : BitVec 64) :
    (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full
        (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ⊢
    |==> ptsToUninit secBuf 32 :=
  Entails.trans
    (bupd_sep_cons (forget_ptsTo secBuf _ 16 (by decide))
      (forget_ptsTo (secBuf + 16#64) _ 16 (by decide)))
    (bupd_mono (uninit_merge secBuf 16 16 (by decide)))

theorem merge_sec_32 (secBuf : BitVec 64) (a b : List (BitVec 8))
    (ha : a.length ≤ 128) (hb : b.length = 32) :
    (ptsTo secBuf .full a ∗
      ptsTo (secBuf + BitVec.ofNat 64 a.length) .full b) ⊢
    ptsTo secBuf .full (a ++ b) := by
  rw [ptsTo_append (by omega)]; exact Entails.rfl

theorem pqxdh_split_cons (addr : BitVec 64) (dq : Dfrac) (b0 : BitVec 8)
    (rest : List (BitVec 8)) (hbnd : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b0 :: rest) =
      (ptsToU8 addr dq b0 ∗ ptsTo (addr + 1#64) dq rest) := by
  simpa [ptsToU8] using ptsTo_append (addr := addr) (dq := dq) (bs1 := [b0])
    (bs2 := rest) (by simp; omega)

theorem pqxdh_split_cons2 (addr : BitVec 64) (dq : Dfrac) (b0 b1 : BitVec 8)
    (rest : List (BitVec 8)) (hbnd : rest.length + 2 ≤ 2 ^ 64) :
    ptsTo addr dq (b0 :: b1 :: rest) =
      (ptsToU8 addr dq b0 ∗ ptsToU8 (addr + 1#64) dq b1 ∗
        ptsTo (addr + 2#64) dq rest) := by
  rw [pqxdh_split_cons addr dq b0 (b1 :: rest) (by simp; omega),
      pqxdh_split_cons (addr + 1#64) dq b1 rest (by omega),
      show (addr + 1#64) + 1#64 = addr + 2#64 by bv_omega]

theorem pqxdh_split_kpk_ct_stk (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 24#64) 4832 =
      (ptsToUninit (ab0 + 24#64) 1 ∗ ptsToUninit (ab0 + 25#64) 3167 ∗
        ptsToUninit (ab0 + 3192#64) 1 ∗ ptsToUninit (ab0 + 3193#64) 1567 ∗
        ptsToUninit (ab0 + 4760#64) 32 ∗ ptsToUninit (ab0 + 4792#64) 64) := by
  rw [ptsToUninit_add (m := 1) (n := 4831) (by decide),
      ptsToUninit_add (m := 3167) (n := 1664) (by decide),
      ptsToUninit_add (m := 1) (n := 1663) (by decide),
      ptsToUninit_add (m := 1567) (n := 96) (by decide),
      ptsToUninit_add (m := 32) (n := 64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem pqxdh_forget_dh_slot (ab0 dhBuf : BitVec 64) :
    (ptsToU64 (ab0 + 24#64) .full 0#64 ∗
      ptsToU64 (ab0 + 32#64) .full dhBuf ∗
      ptsToU64 (ab0 + 40#64) .full 32#64) ⊢
    |==> ptsToUninit (ab0 + 24#64) 24 :=
  Entails.trans
    (bupd_sep_cons (forget_u64 (ab0 + 24#64) 0#64)
      (bupd_sep_cons (forget_u64 (ab0 + 32#64) dhBuf)
        (forget_u64 (ab0 + 40#64) 32#64)))
    (bupd_mono (Entails.trans
      (sepConj_mono_right _ (uninit_merge_off ab0 32 8 8 (by decide)))
      (uninit_merge_off ab0 24 8 16 (by decide))))

theorem pqxdh_forget_dh_err_slots (ab0 lenVal : BitVec 64)
    (pad15 : List (BitVec 8)) :
    (ptsToU64 (ab0 + 16#64) .full lenVal ∗
      ptsToU64 (ab0 + 24#64) .full 1#64 ∗
      ptsToU64 (ab0 + 32#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
      ptsToU64 (ab0 + 40#64) .full (word64OfBytesLE (pad15.drop 7) 0) ∗
      ptsToUninit (ab0 + 48#64) 4808) ⊢
    |==> ptsToUninit (ab0 + 16#64) 4840 := by
  refine Entails.trans
    (bupd_sep_cons (forget_u64 (ab0 + 16#64) lenVal)
      (bupd_sep_cons (forget_u64 (ab0 + 24#64) 1#64)
        (bupd_sep_cons (forget_u64 (ab0 + 32#64) _)
          (Entails.trans (sepConj_mono_left _ (forget_u64 (ab0 + 40#64) _))
            (bupd_frame_r _ _))))) (bupd_mono ?_)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (uninit_merge_off ab0 40 8 4808 (by decide))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (uninit_merge_off ab0 32 8 4816 (by decide)))) ?_
  exact Entails.trans (sepConj_mono_right _ (uninit_merge_off ab0 24 8 4824 (by decide)))
    (uninit_merge_off ab0 16 8 4832 (by decide))

theorem pqxdh_forget_ss_pair (addr : BitVec 64) (ss : List (BitVec 8)) :
    (ptsTo addr .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ⊢
    |==> ptsToUninit addr 32 :=
  Entails.trans
    (bupd_sep_cons
      (forget_ptsTo addr _ 16 (AtomSep.Pure.leBytes128_length _))
      (forget_ptsTo (addr + 16#64) _ 16 (AtomSep.Pure.leBytes128_length _)))
    (bupd_mono (uninit_merge addr 16 16 (by decide)))

theorem pqxdh_prep_hkdf_extract_stk (ab0 : BitVec 64)
    (kBs cBs ss : List (BitVec 8)) (hk : kBs.length = 3168)
    (hc : cBs.length = 1568) :
    (ptsTo (ab0 + 24#64) .full kBs ∗ ptsTo (ab0 + 3192#64) .full cBs ∗
      ptsTo (ab0 + 4760#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (ab0 + 4776#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
      ptsToUninit (ab0 + 4792#64) 64) ⊢
    |==> (ptsToUninit (ab0 + 24#64) 176 ∗ ptsToUninit (ab0 + 200#64) 2992 ∗
      ptsToUninit (ab0 + 3192#64) 1568 ∗
      ptsToUninit (ab0 + 4760#64) 16 ∗ ptsToUninit (ab0 + 4776#64) 16 ∗
      ptsToUninit (ab0 + 4792#64) 16 ∗ ptsToUninit (ab0 + 4808#64) 16 ∗
      ptsToUninit (ab0 + 4824#64) 16 ∗ ptsToUninit (ab0 + 4840#64) 16) := by
  have h3 : (ptsTo (ab0 + 4760#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (ab0 + 4776#64) .full (leBytes128 (word128OfBytesLE ss 16))) ⊢
      |==> ptsToUninit (ab0 + 4760#64) 32 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      pqxdh_forget_ss_pair (ab0 + 4760#64) ss
  rw [← sepConj_assoc (ptsTo (ab0 + 4760#64) .full _)]
  refine Entails.trans
    (bupd_sep_cons (forget_ptsTo (ab0 + 24#64) kBs 3168 hk)
      (bupd_sep_cons (forget_ptsTo (ab0 + 3192#64) cBs 1568 hc)
        (Entails.trans (sepConj_mono_left _ h3) (bupd_frame_r _ _)))) (bupd_mono ?_)
  have hspK : ptsToUninit (ab0 + 24#64) 3168 ⊢
      ptsToUninit (ab0 + 24#64) 176 ∗ ptsToUninit (ab0 + 200#64) 2992 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      uninit_split (ab0 + 24#64) 176 2992 (by decide)
  have hsp96 : (ptsToUninit (ab0 + 4760#64) 32 ∗ ptsToUninit (ab0 + 4792#64) 64) ⊢
      (ptsToUninit (ab0 + 4760#64) 16 ∗ ptsToUninit (ab0 + 4776#64) 16 ∗
        ptsToUninit (ab0 + 4792#64) 16 ∗ ptsToUninit (ab0 + 4808#64) 16 ∗
        ptsToUninit (ab0 + 4824#64) 16 ∗ ptsToUninit (ab0 + 4840#64) 16) := by
    refine Entails.trans (uninit_merge_off ab0 4760 32 64 (by decide)) ?_
    rw [ptsToUninit_add (m := 16) (n := 80) (by decide),
        ptsToUninit_add (m := 16) (n := 64) (by decide),
        ptsToUninit_add (m := 16) (n := 48) (by decide),
        ptsToUninit_add (m := 16) (n := 32) (by decide),
        ptsToUninit_add (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  exact Entails.trans (sepConj_mono hspK (sepConj_mono_right _ hsp96)) (by sep_perm)

theorem pqxdh_merge_sec_ss (secBuf : BitVec 64) (secPre ss : List (BitVec 8))
    (hpre : secPre.length ≤ 160) (hss : ss.length = 32) :
    (ptsTo secBuf .full secPre ∗
      ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full
        (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ss 0)) 0)) ∗
      ptsTo ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) .full
        (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ss 16)) 0))) ⊢
    ptsTo secBuf .full (secPre ++ ss) := by
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128,
      AtomSep.Pure.word128OfBytesLE_leBytes128]
  conv_rhs =>
    rw [← leBytes128_pair_of_len32 hss,
        ptsTo_append (addr := secBuf)
          (by simp only [List.length_append, AtomSep.Pure.leBytes128_length]; omega),
        ptsTo_append (addr := secBuf + BitVec.ofNat 64 secPre.length)
          (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length]
  sep_perm

theorem pqxdh_pack_hmac144 (F : ShaCompress) (addr : BitVec 64)
    (prk bufPad : List (BitVec 8)) (hal : addr.toNat % 4 = 0)
    (hbnd : addr.toNat + 144 ≤ 2 ^ 64)
    (hbp : bufPad.length = 63 - ([] : List (BitVec 8)).length % 64) :
    let hmacBs := hmacSha256Bytes F prk [] bufPad
    (ptsTo addr .full (leBytes128 (word128OfBytesLE hmacBs 0)) ∗
      ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
      ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
      ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE hmacBs 48)) ∗
      ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE hmacBs 64)) ∗
      ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
      ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
      ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
      ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE hmacBs 128))) ⊢
    HmacSha256At F addr .full prk [] := by
  dsimp only [HmacSha256At]
  have h144 := hmacSha256Bytes_length F prk [] bufPad hbp
  refine Entails.trans ?_ (sepExists_intro _ bufPad)
  rw [split_hmac144_9_single addr (hmacSha256Bytes F prk [] bufPad) h144]
  exact pure_sepConj_intro_left ⟨hal, hbnd, hbp⟩ Entails.rfl

theorem pqxdh_forget_zero96 (addr : BitVec 64) :
    (ptsTo addr .full (leBytes128 0#128) ∗
      ptsTo (addr + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (addr + 32#64) .full (leBytes128 0#128) ∗
      ptsTo (addr + 48#64) .full (leBytes128 0#128) ∗
      ptsTo (addr + 64#64) .full (leBytes128 0#128) ∗
      ptsTo (addr + 80#64) .full (leBytes128 0#128)) ⊢
    |==> ptsToUninit addr 96 := by
  have h := fun a => forget_ptsTo a (leBytes128 0#128) 16 (AtomSep.Pure.leBytes128_length _)
  refine Entails.trans
    (bupd_sep_cons (h addr) (bupd_sep_cons (h (addr + 16#64))
      (bupd_sep_cons (h (addr + 32#64)) (bupd_sep_cons (h (addr + 48#64))
        (bupd_sep_cons (h (addr + 64#64)) (h (addr + 80#64))))))) (bupd_mono ?_)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (uninit_merge_off addr 64 16 16 (by decide)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (uninit_merge_off addr 48 16 32 (by decide))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (uninit_merge_off addr 32 16 48 (by decide)))) ?_
  exact Entails.trans (sepConj_mono_right _ (uninit_merge_off addr 16 16 64 (by decide)))
    (uninit_merge addr 16 80 (by decide))

theorem pqxdh_forget_hmac144_9 (addr : BitVec 64) (hmacBs : List (BitVec 8)) :
    (ptsTo addr .full (leBytes128 (word128OfBytesLE hmacBs 0)) ∗
      ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
      ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
      ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE hmacBs 48)) ∗
      ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE hmacBs 64)) ∗
      ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
      ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
      ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
      ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE hmacBs 128))) ⊢
    |==> (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗
      ptsToUninit (addr + 32#64) 16 ∗ ptsToUninit (addr + 48#64) 16 ∗
      ptsToUninit (addr + 64#64) 16 ∗ ptsToUninit (addr + 80#64) 16 ∗
      ptsToUninit (addr + 96#64) 16 ∗ ptsToUninit (addr + 112#64) 16 ∗
      ptsToUninit (addr + 128#64) 16) := by
  have h := fun a k => forget_ptsTo a (leBytes128 (word128OfBytesLE hmacBs k)) 16
    (AtomSep.Pure.leBytes128_length _)
  exact bupd_sep_cons (h addr 0) (bupd_sep_cons (h (addr + 16#64) 16)
    (bupd_sep_cons (h (addr + 32#64) 32) (bupd_sep_cons (h (addr + 48#64) 48)
      (bupd_sep_cons (h (addr + 64#64) 64) (bupd_sep_cons (h (addr + 80#64) 80)
        (bupd_sep_cons (h (addr + 96#64) 96)
          (bupd_sep_cons (h (addr + 112#64) 112) (h (addr + 128#64) 128))))))))

theorem pqxdh_forget_hmacAt_split6 (F : ShaCompress) (addr : BitVec 64)
    (prk : List (BitVec 8)) :
    HmacSha256At F addr .full prk [] ⊢
    |==> (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗
      ptsToUninit (addr + 32#64) 16 ∗ ptsToUninit (addr + 48#64) 16 ∗
      ptsToUninit (addr + 64#64) 16 ∗ ptsToUninit (addr + 80#64) 16 ∗
      ptsToUninit (addr + 96#64) 48) := by
  dsimp only [HmacSha256At]
  refine sepExists_elim fun bp => pure_sepConj_elim_left fun ⟨_, _, hbp⟩ => ?_
  refine Entails.trans (forget_ptsTo _ _ 144 (hmacSha256Bytes_length F prk [] bp hbp))
    (bupd_mono ?_)
  rw [ptsToUninit_add (m := 16) (n := 128) (by decide),
      ptsToUninit_add (m := 16) (n := 112) (by decide),
      ptsToUninit_add (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide),
      ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

/-- Unpacks a successful `CurveAgreementResultOwn` without unfolding unrelated
`RustBoxSliceOwn` predicates in the context. -/
theorem open_curve_agree_ok {mHeap : Nat → Nat → SepProp}
    {mBlock : BitVec 64 → Nat → SepProp} {pa sa : Nat}
    {addr : BitVec 64} {sk : PrivateKey} {pk : PublicKey}
    (hne : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false) :
    CurveAgreementResultOwn mHeap mBlock pa sa addr sk pk ⊢
    ∃ₛ buf : BitVec 64,
      ⌜buf ≠ 0#64 ∧ buf.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 addr .full 0#64 ∗ ptsToU64 (addr + 8#64) .full buf ∗
      ptsToU64 (addr + 16#64) .full 32#64 ∗
      ptsTo buf .full (x25519Ref sk.bytes pk.bytes).toList ∗ mBlock buf 32 ∗
      mHeap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  have h32 : (x25519Ref sk.bytes pk.bytes).toList.length = 32 :=
    (x25519Ref _ _).toList_length
  dsimp only [CurveAgreementResultOwn]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine pure_sepConj_elim_left fun _ => ?_
  dsimp only [RustBoxSliceOwn]
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun buf => ?_
  rw [sepConj_assoc (⌜_⌝), AtomSep.sepConj_comm (ptsToU64 addr .full 0#64), sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hne', hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ buf)
  simp only [h32, show ¬(32 = 0) by decide, ↓reduceIte,
    BitVec.add_assoc, BitVec.reduceAdd] at hbnd ⊢
  exact pure_sepConj_intro_left ⟨hne', hbnd⟩ (by sep_perm)

/-- Unpacks a zero-agreement `CurveAgreementResultOwn` into its tag and 15-byte
padding words at `ab0 + 24`. -/
theorem open_curve_agree_err {mHeap : Nat → Nat → SepProp}
    {mBlock : BitVec 64 → Nat → SepProp} {pa sa : Nat}
    {ab0 : BitVec 64} {sk : PrivateKey} {pk : PublicKey}
    (hz : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = true) :
    CurveAgreementResultOwn mHeap mBlock pa sa (ab0 + 24#64) sk pk ⊢
    ∃ₛ pad15 : List (BitVec 8),
      ⌜pad15.length = 15⌝ ∗
      ptsToU64 (ab0 + 24#64) .full 1#64 ∗
      ptsToU64 (ab0 + 32#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
      ptsToU64 (ab0 + 40#64) .full (word64OfBytesLE (pad15.drop 7) 0) ∗
      mHeap pa sa := by
  dsimp only [CurveAgreementResultOwn]
  simp only [hz, ↓reduceIte]
  refine sepExists_elim fun pad15 => pure_sepConj_elim_left fun ⟨_, hp15⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad15)
  refine pure_sepConj_intro_left hp15
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (split_dh_err_pad15 ab0 pad15 hp15)))
      (by sep_perm))

/-- Unpacks a single non-empty `RustBoxSliceOwn` without unfolding sibling boxes. -/
theorem open_rust_box_nz {mBlock : BitVec 64 → Nat → SepProp}
    {boxPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) (hnz : n ≠ 0) :
    RustBoxSliceOwn mBlock boxPtr dq bs ⊢
    ∃ₛ bufPtr : BitVec 64,
      ⌜boxPtr.toNat + 16 ≤ 2 ^ 64 ∧ n < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
        bufPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU64 boxPtr dq bufPtr ∗
      ptsToU64 (boxPtr + 8#64) dq (BitVec.ofNat 64 n) ∗
      ptsTo bufPtr dq bs ∗
      (if dq = .full then mBlock bufPtr n else emp) := by
  dsimp only [RustBoxSliceOwn]
  simp only [hlen, hnz, ↓reduceIte]; exact Entails.rfl

theorem pqxdh_repack_params_outer (mBlock : BitVec 64 → Nat → SepProp)
    (paramsPtr ctBoxPtr : BitVec 64) (dqP : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec pad6 : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (hpar304 : paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6) :
    (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
      KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
      IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
      PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
      KemKeyPairOwn mBlock (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
      ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
      OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
      ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
      ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
    RecipientParamsOwn mBlock paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
  dsimp only [RecipientParamsOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad6)
  exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl

theorem pqxdh_repack_spk_ik (paramsPtr : BitVec 64) (dqP : Dfrac)
    (ourSpkKp : KeyPair) (theirIk : IdentityKey)
    (hpar304 : paramsPtr.toNat + 304 ≤ 2 ^ 64) :
    (PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
      PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
      PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey) ⊢
    (KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
      IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk) := by
  dsimp only [KeyPairAt, IdentityKeyAt]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← sepConj_assoc]
  exact sepConj_mono_left _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl)

theorem pqxdh_repack_id_spk (paramsPtr : BitVec 64) (dqP : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (hpar304 : paramsPtr.toNat + 304 ≤ 2 ^ 64) :
    (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
      PrivateKeyAt (paramsPtr + 0x20#64) dqP ourIdSk ∗
      PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
      PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
      PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey) ⊢
    (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
      KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
      IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk) := by
  have h1 : (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
      PrivateKeyAt (paramsPtr + 0x20#64) dqP ourIdSk) ⊢
      IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk := by
    dsimp only [IdentityKeyPairAt, IdentityKeyAt]
    exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  sep_rw [h1, pqxdh_repack_spk_ik paramsPtr dqP ourSpkKp theirIk hpar304]; sep_perm

theorem pqxdh_repack_opt_none (paramsPtr : BitVec 64) (dqP : Dfrac)
    (opkPad : List (BitVec 8)) (hpar304 : paramsPtr.toNat + 304 ≤ 2 ^ 64)
    (hopkPad : opkPad.length = 64) :
    (ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗ ptsTo (paramsPtr + 0xe9#64) dqP opkPad) ⊢
    OptKeyPairAt (paramsPtr + 0xe8#64) dqP none := by
  dsimp only [OptKeyPairAt]
  refine Entails.trans ?_ (sepExists_intro _ opkPad)
  refine pure_sepConj_intro_left ⟨by bv_omega, hopkPad⟩ ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

theorem pqxdh_repack_opt_some (paramsPtr : BitVec 64) (dqP : Dfrac)
    (opk : KeyPair) (hpar304 : paramsPtr.toNat + 304 ≤ 2 ^ 64) :
    (ptsToU8 (paramsPtr + 0xe8#64) dqP 1#8 ∗
      PublicKeyAt (paramsPtr + 0xe9#64) dqP opk.publicKey ∗
      PrivateKeyAt (paramsPtr + 0x109#64) dqP opk.privateKey) ⊢
    OptKeyPairAt (paramsPtr + 0xe8#64) dqP (some opk) := by
  dsimp only [OptKeyPairAt, KeyPairAt]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact pure_sepConj_intro_left (by bv_omega)
    (sepConj_mono Entails.rfl (pure_sepConj_intro_left (by bv_omega) Entails.rfl))

theorem pqxdh_repack_box (mBlock : BitVec 64 → Nat → SepProp)
    (boxPtr bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : boxPtr.toNat + 16 ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64)
    (hnz : bs.length ≠ 0) :
    (ptsToU64 boxPtr dq bufPtr ∗
      ptsToU64 (boxPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗
      (if dq = .full then mBlock bufPtr bs.length else emp)) ⊢
    RustBoxSliceOwn mBlock boxPtr dq bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hnz, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨h16, hlt, hne, hbnd⟩ (by sep_frame)

theorem pqxdh_repack_kem (mBlock : BitVec 64 → Nat → SepProp)
    (kemPtr : BitVec 64) (dq : Dfrac) (kpkPub kpkSec : List (BitVec 8))
    (h32 : kemPtr.toNat + 32 ≤ 2 ^ 64) (hpub : kpkPub.length = 1568)
    (hsec : kpkSec.length = 3168) :
    (RustBoxSliceOwn mBlock kemPtr dq kpkPub ∗
      RustBoxSliceOwn mBlock (kemPtr + 16#64) dq kpkSec) ⊢
    KemKeyPairOwn mBlock kemPtr dq kpkPub kpkSec := by
  dsimp only [KemKeyPairOwn]
  exact pure_sepConj_intro_left ⟨h32, hpub, hsec⟩ Entails.rfl

/-! ## 3. Shared Environment (`PqxdhMutEnv`), Shorthands & Top-Level Lift -/

/-- Parameterized VDec environment for `<Pqxdh as Handshake>::accept` mutants
requiring only the `pqxdhInfoBytes` `.rodata` atom and an arbitrary `acceptRes`
and `secCap ∈ {192, 160}`. -/
structure PqxdhMutEnv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (acceptRes :
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (dp ep xp : IRCallSpec → Prop)
    (post tailPost : List Val → SepProp)
    (exitHook : Nat → List Val → SepProp → Prop) where
  ab : AllocaId → BitVec 64
  hab_bnd : (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT
  hab_mod16 : (ab 0).toNat % 16 = 8
  sretPtr : BitVec 64
  paramsPtr : BitVec 64
  ctBoxPtr : BitVec 64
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
  ourOpkKp : Option KeyPair
  selfSess : Bool
  physAvail : Nat
  slotsAvail : Nat
  hsretAl : sretPtr.toNat % 8 = 0
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hpa0 : pqxdhAcceptPhysNeed ≤ physAvail
  hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail
  hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl
  hret_err : ∀ (err : SignalProtocolError) (pa sa : Nat),
    acceptRes = .error err →
    physAvail - pqxdhAcceptPhysNeed ≤ pa →
    slotsAvail - pqxdhAcceptSlotsNeed ≤ sa →
    (ctx ∗ PqxdhAcceptResultOwn m.Block sretPtr .full (.error err) ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa) ⊢ tailPost []
  hpost_of_tail : (tailPost [] ∗ ptsToUninit (ab 0) 4856) ⊢ post []
  secCap : Nat := 192
  hsecCap : secCap = 192 ∨ secCap = 160 := by omega

/-- Staged HMAC-SHA256 state + zeroed 96-byte OKM buffer on stack at `B44`/`B38`. -/
abbrev PqxdhHmacStage (infoAddr ab0 : BitVec 64) (hmacBs : List (BitVec 8)) : SepProp :=
  ptsToUninit ab0 24 ∗
  ptsToU64 (ab0 + 24#64) .full infoAddr ∗
  ptsToU64 (ab0 + 32#64) .full 46#64 ∗
  ptsToUninit (ab0 + 40#64) 16 ∗
  ptsTo (ab0 + 56#64) .full (leBytes128 (word128OfBytesLE hmacBs 0)) ∗
  ptsTo (ab0 + 72#64) .full (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
  ptsTo (ab0 + 88#64) .full (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
  ptsTo (ab0 + 104#64) .full (leBytes128 (word128OfBytesLE hmacBs 48)) ∗
  ptsTo (ab0 + 120#64) .full (leBytes128 (word128OfBytesLE hmacBs 64)) ∗
  ptsTo (ab0 + 136#64) .full (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
  ptsTo (ab0 + 152#64) .full (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
  ptsTo (ab0 + 168#64) .full (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
  ptsTo (ab0 + 184#64) .full (leBytes128 (word128OfBytesLE hmacBs 128)) ∗
  ptsToUninit (ab0 + 200#64) 2992 ∗
  ptsToUninit (ab0 + 3192#64) 16 ∗
  ptsTo (ab0 + 3208#64) .full (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
  ptsToUninit (ab0 + 3224#64) 16 ∗
  ptsToUninit (ab0 + 3240#64) 16 ∗
  ptsToUninit (ab0 + 3256#64) 16 ∗
  ptsTo (ab0 + 3272#64) .full (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
  ptsTo (ab0 + 3288#64) .full (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
  ptsTo (ab0 + 3304#64) .full (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
  ptsTo (ab0 + 3320#64) .full (leBytes128 (word128OfBytesLE hmacBs 128)) ∗
  ptsToUninit (ab0 + 3336#64) 1424 ∗
  ptsTo (ab0 + 4760#64) .full (leBytes128 0#128) ∗
  ptsTo (ab0 + 4776#64) .full (leBytes128 0#128) ∗
  ptsTo (ab0 + 4792#64) .full (leBytes128 0#128) ∗
  ptsTo (ab0 + 4808#64) .full (leBytes128 0#128) ∗
  ptsTo (ab0 + 4824#64) .full (leBytes128 0#128) ∗
  ptsTo (ab0 + 4840#64) .full (leBytes128 0#128)

section TailBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {acceptRes :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
  {dp ep xp : IRCallSpec → Prop}
  {post tailPost : List Val → SepProp}
  {exitHook : Nat → List Val → SepProp → Prop}

abbrev PqxdhMutEnv.paramsOwn
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook) : SepProp :=
  RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
    e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
    e.ourOpkKp e.selfSess

abbrev PqxdhMutEnv.ctBoxOwn
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook) : SepProp :=
  RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs

abbrev PqxdhMutEnv.unpackedParams
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (pad6 : List (BitVec 8)) : SepProp :=
  PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
  PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk ∗
  PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
  PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey ∗
  PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
  PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
  KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
  ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
  OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
  ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
  ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6

abbrev PqxdhMutEnv.b41State
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (secBuf ctPtr : BitVec 64) (secPre ctRest : List (BitVec 8))
    (pa sa : Nat) : SepProp :=
  ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
  ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
  ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
  ptsToUninit (e.ab 0 + 24#64) 4832 ∗
  ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
  ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ∗
  m.Block secBuf e.secCap ∗ e.paramsOwn ∗
  ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
  ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
  ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗
  (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗ m.Heap pa sa

abbrev PqxdhMutEnv.ctErrOk
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook) : Prop :=
  (e.ctBs = [] → acceptRes = .error .noKeyTypeIdentifier) ∧
  (∀ b0 ctRest, e.ctBs = b0 :: ctRest → b0 ≠ 8#8 → acceptRes = .error (.badKeyType b0)) ∧
  (∀ ctRest, e.ctBs = 8#8 :: ctRest → (8#8 :: ctRest).length ≠ 1569 →
    acceptRes = .error (.badKeyLength e.ctBs.length))

abbrev PqxdhMutEnv.dh1
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook) : List (BitVec 8) :=
  (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList

abbrev PqxdhMutEnv.dh2
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook) : List (BitVec 8) :=
  (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList

abbrev PqxdhMutEnv.dh3
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook) : List (BitVec 8) :=
  (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList

theorem PqxdhMutEnv.ab0_bnd
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (off len : Nat) (h : off + len ≤ 4856) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 := e.hab_bnd
  have h2 : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  bv_omega

theorem PqxdhMutEnv.repack_unpacked
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {pad6 : List (BitVec 8)} (hpar304 : e.paramsPtr.toNat + 304 ≤ 2 ^ 64)
    (hpad6 : pad6.length = 6) :
    (PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
      PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk ∗
      PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
      PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
      PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
      KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
      ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
      OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
      ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
      ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢ e.paramsOwn := by
  have h1 := pqxdh_repack_id_spk e.paramsPtr e.dqP e.ourIk e.ourIdSk
    e.ourSpkKp e.theirIk hpar304
  have h2 := pqxdh_repack_params_outer m.Block e.paramsPtr e.ctBoxPtr e.dqP
    e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec pad6
    e.ourOpkKp e.selfSess hpar304 hpad6
  sep_rw [h1]; exact Entails.trans (by sep_perm) h2

/-- Shorthand `IRReachesExit` over `pqxdhAcceptIR` and `pqxdhAcceptCallees`. -/
abbrev PqxdhMutReaches
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (bid : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReachesExit pqxdhAcceptIR (pqxdhAcceptCallees pl m dp ep xp) e.ab
    post tailPost exitHook bid args P

/-- Canonical `AbiSpec` wrapper used by `pqxdh_lift_accept_ok`. -/
abbrev pqxdhLiftPostSpec (ctx : SepProp) (m : MallocngIface onExit pl)
    (preOk : Bool)
    (acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (selfSess : Bool) (physAvail slotsAvail : Nat) : AbiSpec :=
  let s := pqxdhAcceptSpecOf preOk acceptRes m.Heap m.Block sretPtr paramsPtr
    ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec
    ctBs ourOpkKp selfSess physAvail slotsAvail pqxdhAcceptPhysNeed
    pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
  { stackNeed := 4944 + pqxdhAcceptSubStack m, pre := fun rb => ctx ∗ s.pre rb, post := s.post }

private theorem irReaches_tail_eq {ir : IRFn} {callees : CalleeEnv}
    {ab : AllocaId → BitVec 64} {post tailPost1 tailPost2 : List Val → SepProp}
    {bid : Nat} {args : List Val} {P : SepProp}
    (h : tailPost1 = tailPost2)
    (hr : VDec.IR.IRReaches ir callees ab post bid args P tailPost1) :
    VDec.IR.IRReaches ir callees ab post bid args P tailPost2 :=
  h ▸ hr

/-- Unified top-level VDec ABI bridge for any `<Pqxdh as Handshake>::accept`
mutant (`Bug02`, `Bug03`, `Bug31`, `SmallSubgroup`) matching the 4944 B frame
and `[4856]` alloca layout, constructing `e : PqxdhMutEnv` with definitionally
known fields. -/
theorem pqxdh_lift_accept_ok
    (atom : CodeAtom) (cfg : FnMachCFG) (hints : FnHints) (ir : IRFn)
    (callees : CalleeEnv) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (preOk : Bool)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat) (secCap : Nat) (hsecCap : secCap = 192 ∨ secCap = 160)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hdecomp : checkFnDecompiled atom cfg hints ir = true)
    (hall64 : hints.allBlockIn64 = true)
    (hcfgE : cfg.entry = 0) (hirE : ir.entry = 0)
    (hframe : hints.layout.frameSize = 4944) (hallocas : ir.allocas = [4856])
    (hcallees : CalleeAbiEnv onExit atom pl ctx (pqxdhAcceptSubStack m)
      cfg.symSigs callees cfg.sretSyms .sysv cfg.symSimdSigs)
    (hbody : ∀ (ab : AllocaId → BitVec 64)
      (hab_bnd : (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT)
      (hab_mod16 : (ab 0).toNat % 16 = 8)
      (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
      (_hterm_imp : preOk = true → Kyber1024DecapsTerminates kpkSec)
      (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail),
      let ps := pqxdhLiftPostSpec ctx m preOk acceptRes sretPtr paramsPtr ctBoxPtr
        dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail
      let pTail : List Val → SepProp := fun rv =>
        VDec.Lift.abiCallPostSret ps [.i64 sretPtr, .i64 paramsPtr] 0 rv
      let pPost : List Val → SepProp := fun rv =>
        pTail rv ∗ VDec.IR.allocasUninit ab ir.allocas 0
      let hret_any : ∀ pa sa, physAvail - pqxdhAcceptPhysNeed ≤ pa →
          slotsAvail - pqxdhAcceptSlotsNeed ≤ sa →
          (ctx ∗ PqxdhAcceptResultOwn m.Block sretPtr .full acceptRes ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap pa sa) ⊢ pTail [] :=
        fun pa sa hpa hsa => by
          change _ ⊢ ps.post (VDec.Lift.regsOfArgsSret [.i64 sretPtr, .i64 paramsPtr]) {}
          dsimp only [ps, pqxdhLiftPostSpec, pqxdhAcceptSpecOf]
          refine Entails.trans ?_ (sepExists_intro _ pa)
          refine Entails.trans ?_ (sepExists_intro _ sa)
          exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_cancel)
      let e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
          (pqxdhMutEp F m) (pqxdhMutXp F m) pPost pTail (fun _ _ _ => False) :=
        { ab, hab_bnd, hab_mod16, sretPtr, paramsPtr, ctBoxPtr, dqP, dqCt,
          ourIk, ourIdSk, ourSpkKp, theirIk, theirEk, kpkPub, kpkSec, ctBs,
          ourOpkKp, selfSess, physAvail, slotsAvail, hsretAl, hsret104, hpa0, hsa0,
          hro362, secCap, hsecCap,
          hret_err := fun err pa sa heval hpa hsa => by rw [← heval]; exact hret_any pa sa hpa hsa,
          hpost_of_tail := by
            dsimp only [pPost, pTail]; rw [hallocas]
            dsimp only [VDec.IR.allocasUninit]; sep_perm }
      IRReachesExit ir callees ab pPost pTail (fun _ _ _ => False) 0
        [.i64 sretPtr, .i64 paramsPtr]
        (ctx ∗ ptsToUninit (ab 0) 4856 ∗ ptsToUninit sretPtr 104 ∗
          e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap physAvail slotsAvail))
    (hallOffs : hints.layout.allocaOffs = [8] := by decide)
    (hentryBin : ∃ eb, hints.blockIns[0]? = some eb ∧
      eb.ssaLocs = VDec.Lift.abiEntryLocsSret 1 := by exact ⟨_, rfl, rfl⟩)
    (hrets : hints.retRegs = VDec.Lift.abiRetRegs 0 := by rfl)
    (hnonnull0 : ({ hints.layout with maxCalleeStack := 0 } :
      VDec.Lift.FrameLayout).allAllocasNonNull = true := by decide)
    (hcallAddr : callees.hasCallAddr = fun _ _ => False := by rfl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pqxdhAcceptSpecOf preOk acceptRes m.Heap m.Block sretPtr paramsPtr
        ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec
        ctBs ourOpkKp selfSess physAvail slotsAvail pqxdhAcceptPhysNeed
        pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)) := by
  rcases hentryBin with ⟨entryBin, hbin, hlocs⟩
  apply abiCallOk_absorb_ctx
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    atom cfg hints ir callees _ 1 0 (pqxdhAcceptSubStack m) hcode hdecomp hall64
    (by rw [hcfgE]; exact hbin) hlocs hrets (by dsimp only [pqxdhAcceptSpecOf]; rw [hframe])
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_ (by decide)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero
      _ _ hnonnull0)
    (hcallAddr := by intro _ _ _ _ h; rw [hcallAddr] at h; exact False.elim h)
  intro ab args hallBnd
  have hbad : ∀ a,
      (abiCallSpecSret 1 0 (pqxdhLiftPostSpec ctx m preOk acceptRes sretPtr paramsPtr
        ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail)).pre a = ⌜False⌝ →
      VDec.IR.IRReaches ir callees ab
        (fun rv => (abiCallSpecSret 1 0 (pqxdhLiftPostSpec ctx m preOk acceptRes sretPtr
          paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub
          kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail)).post a rv ∗
          VDec.IR.allocasUninit ab ir.allocas 0)
        ir.entry a
        ((abiCallSpecSret 1 0 (pqxdhLiftPostSpec ctx m preOk acceptRes sretPtr paramsPtr
          ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
          ourOpkKp selfSess physAvail slotsAvail)).pre a ∗
          VDec.IR.allocasUninit ab ir.allocas 0)
        (match ir.allocas with
          | [] => fun rv => (abiCallSpecSret 1 0 (pqxdhLiftPostSpec ctx m preOk acceptRes
              sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
              kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail)).post a rv ∗
              VDec.IR.allocasUninit ab [] 0
          | _ => (abiCallSpecSret 1 0 (pqxdhLiftPostSpec ctx m preOk acceptRes sretPtr
              paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub
              kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail)).post a) := by
    intro a ha; rw [ha]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.pure_left False.elim)
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · exact hbad _ rfl
  · cases v0 <;> exact hbad _ rfl
  · cases v0 with
    | i32 _ | v128 _ | flags _ => exact hbad _ rfl
    | i64 a8 =>
      cases v1 with
      | i32 _ | v128 _ | flags _ => exact hbad _ rfl
      | i64 a0 =>
        dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
          VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecOf]
        simp only [
          show ({ x8 := a8 : MachineRegs }.writeReg64 (Arm64.Reg.gpr 0#5) a0).x8 = a8 from rfl,
          show ({ x8 := a8 : MachineRegs }.writeReg64 (Arm64.Reg.gpr 0#5) a0).x0 = a0 from rfl]
        have hab_bnd : (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT :=
          (hallBnd.1 0 4856 (by rw [hallocas]; rfl)).2
        have hab_mod16 : (ab 0).toNat % 16 = 8 := by
          simpa using hallBnd.2 0 8 (by rw [hallOffs]; rfl)
        refine VDec.IR.IRReaches.conseq
          (by sep_perm : _ ⊢
            ⌜a8 = sretPtr ∧ a0 = paramsPtr ∧ sretPtr.toNat % 8 = 0 ∧
              sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
              (preOk = true → Kyber1024DecapsTerminates kpkSec) ∧
              pqxdhAcceptPhysNeed ≤ physAvail ∧ pqxdhAcceptSlotsNeed ≤ slotsAvail⌝ ∗
            (ctx ∗ ptsToUninit sretPtr 104 ∗
              RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
              RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
              m.Heap physAvail slotsAvail ∗ VDec.IR.allocasUninit ab ir.allocas 0)) ?_
        refine VDec.IR.IRReaches.pure_left
          fun ⟨hsretEq, hparEq, hsretAl, hsret104, hterm_imp, hpa0, hsa0⟩ => ?_
        subst a8 a0
        have hb := hbody ab hab_bnd hab_mod16 hsretAl hsret104 hterm_imp hpa0 hsa0
        rw [hirE]
        refine VDec.IR.IRReaches.conseq
          (by rw [hallocas]; dsimp only [VDec.IR.allocasUninit]; sep_perm :
            _ ⊢ ctx ∗ ptsToUninit (ab 0) 4856 ∗ ptsToUninit sretPtr 104 ∗
              RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
              RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap physAvail slotsAvail) ?_
        exact irReaches_tail_eq (by rw [hallocas]; rfl)
          (irReachesCore_of_exitFalse hb)
  · cases v0 <;> · try (cases v1); all_goals exact hbad _ rfl

/-! ## 4. Shared Error, Dealloc, CT-Header & Post-Decaps HKDF Blocks -/

/-- `B59 [secBuf, e.secCap] → B60`: deallocate secret buffer and return. -/
theorem pqxdh_mut_b59_dealloc_ret
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {pa sa : Nat} {R : SepProp}
    (hsecNe : secBuf ≠ 0#64) (hret : (R ∗ m.Heap pa sa) ⊢ tailPost []) :
    PqxdhMutReaches e 59 [.i64 secBuf, .i64 (BitVec.ofNat 64 e.secCap)]
      (ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_call (freeBlockNoRefundSpec m.Heap m.Block secBuf e.secCap pa sa m.freeStackNeed)
  · ir_steps; ir_enter; ir_ret
    · sep_rw [hret]; exact Entails.trans (by sep_perm) e.hpost_of_tail

/-- `B58 [e.secCap] → B59 → B60`: load `secBuf`, reclaim `ab 0`, dealloc `secCap` B. -/
theorem pqxdh_mut_b58_dealloc_ret
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {pa sa : Nat} {R : SepProp}
    (hsecNe : secBuf ≠ 0#64) (hret : (R ∗ m.Heap pa sa) ⊢ tailPost []) :
    PqxdhMutReaches e 58 [.i64 (BitVec.ofNat 64 e.secCap)]
      (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ R) := by
  ir_enter; ir_steps
  ir_sep_apply (forget_u64 (e.ab 0 + 8#64) secBuf)
  ir_sep_apply (uninit_merge (e.ab 0) 8 8 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 16 4840 (by decide))
  exact IRReachesExit.conseq (by sep_frame) (pqxdh_mut_b59_dealloc_ret e hsecNe hret)

private theorem pqxdh_mut_dh_err_pack_b58
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {pa sa : Nat} (hsecNe : secBuf ≠ 0#64)
    (heval : acceptRes = .error .invalidKeyAgreement)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa)
    (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhMutReaches e 58 [.i64 (BitVec.ofNat 64 e.secCap)]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToU32 e.sretPtr .full 1#32 ∗ ptsToUninit (e.sretPtr + 4#64) 4 ∗
        ptsToU64 (e.sretPtr + 8#64) .full
          ((8#64 &&& 0xffffffffffff#64 ||| 0x8000000000000000#64) ||| 2#64) ∗
        ptsToU64 ((e.sretPtr + 8#64) + 8#64) .full (0#64 &&& 255#64) ∗
        ptsToUninit (e.sretPtr + 24#64) 32 ∗ ptsToUninit (e.sretPtr + 56#64) 48 ∗
        ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗
        e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa sa) := by
  ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 e.secCap))
  ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
  ir_materialize_uninit (e.sretPtr + 24#64), mid32, hmid32
  ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
  rw [show ((8 : BitVec 64) &&& 0xffffffffffff ||| 0x8000000000000000 ||| 2) =
        speTagBaseWord + 10#64 by decide,
      show ((0 : BitVec 64) &&& 255) = 0#64 by decide,
      show (e.sretPtr + (8 : BitVec 64)) + (8 : BitVec 64) =
        e.sretPtr + 16#64 by bv_omega]
  ir_sep_apply (pack_pqxdh_copy_err m.Block e.sretPtr 10
    (speTagBaseWord + 10#64) 0#64 pad4 mid32 tail48 .invalidKeyAgreement
    e.hsret104 hpad4 hmid32 htail48 rfl (by decide) (fun _ h => h) (by decide))
  exact IRReachesExit.conseq (by sep_frame)
    (pqxdh_mut_b58_dealloc_ret e
      (R := ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error .invalidKeyAgreement) ∗
        e.paramsOwn ∗ e.ctBoxOwn)
      hsecNe (Entails.trans (by sep_perm)
        (e.hret_err .invalidKeyAgreement pa sa heval hpa hsa)))

/-- `B15` (`dh1..3 == 0` error): `B15 → B19 → B24 → B58 → B59 → B60`. -/
theorem pqxdh_mut_b15_dh_err
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf w2 : BitVec 64} {pa sa : Nat} {p7 : List (BitVec 8)}
    (hp7 : p7.length = 7) (hsecNe : secBuf ≠ 0#64)
    (heval : acceptRes = .error .invalidKeyAgreement)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa)
    (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhMutReaches e 15
      [.i64 (word64OfBytesLE (3#8 :: p7) 0), .i64 e.sretPtr, .i64 w2]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗ e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa sa) := by
  ir_enter; rw [trunc32_and_ff_of_head3 p7 hp7]
  ir_branch hgt
  · ir_enter
    ir_branch hne
    · ir_enter; ir_sep_apply (split_sret104_copy_err e.sretPtr); ir_steps
      ir_branch hnz
      · exact IRReachesExit.conseq (by sep_frame)
          (pqxdh_mut_dh_err_pack_b58 e hsecNe heval hpa hsa)
      · exfalso; rcases e.hsecCap with hc | hc <;> rw [hc] at hnz <;> revert hnz <;> decide
    · exfalso; revert hne; decide
  · exfalso; revert hgt; decide

/-- `B32` (`dh4 == 0` error): `B32 → B49 → B53 → B54 → B58 → B59 → B60`. -/
theorem pqxdh_mut_b32_dh4_err
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf w2 : BitVec 64} {pa sa : Nat} {p7 : List (BitVec 8)}
    (hp7 : p7.length = 7) (hsecNe : secBuf ≠ 0#64)
    (heval : acceptRes = .error .invalidKeyAgreement)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa)
    (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhMutReaches e 32
      [.i64 (word64OfBytesLE (3#8 :: p7) 0), .i64 w2, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗ e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa sa) := by
  ir_enter; rw [trunc32_and_ff_of_head3 p7 hp7]
  ir_branch hgt
  · ir_enter
    ir_branch hne
    · ir_enter; ir_enter; ir_sep_apply (split_sret104_copy_err e.sretPtr); ir_steps
      ir_branch hnz
      · exact IRReachesExit.conseq (by sep_frame)
          (pqxdh_mut_dh_err_pack_b58 e hsecNe heval hpa hsa)
      · exfalso; rcases e.hsecCap with hc | hc <;> rw [hc] at hnz <;> revert hnz <;> decide
    · exfalso; revert hne; decide
  · exfalso; revert hgt; decide

/-- `B57` (ciphertext header error): writes `SignalProtocolError` and exits via
`B58 → B59 → B60`. -/
theorem pqxdh_mut_b57_ct_err
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf w1 : BitVec 64} {tag pa sa : Nat} {err : SignalProtocolError}
    (hsecNe : secBuf ≠ 0#64) (heval : acceptRes = .error err)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hmatch : ∀ rv : SpeRuntimeVal,
      (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa)
    (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhMutReaches e 57
      [.i64 e.sretPtr, .i64 (speTagBaseWord + BitVec.ofNat 64 tag), .i64 w1]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗ e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa sa) := by
  ir_enter; ir_sep_apply (split_sret104_ct_err e.sretPtr); ir_steps
  ir_branch hze
  · exfalso; rcases e.hsecCap with hc | hc <;> rw [hc] at hze <;> revert hze <;> decide
  · ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 e.secCap))
    ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
    ir_materialize_uninit (e.sretPtr + 32#64), mid24, hmid24
    ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
    have hmerge32 :
        (ptsToU64 (e.sretPtr + 24#64) .full 1568#64 ∗
          ptsTo (e.sretPtr + 32#64) .full mid24) =
        ptsTo (e.sretPtr + 24#64) .full (leBytes64 1568#64 ++ mid24) := by
      unfold ptsToU64
      rw [ptsTo_append (by simp [hmid24]), show (leBytes64 1568#64).length = 8 by simp,
          show (e.sretPtr + 24#64) + 8#64 = e.sretPtr + 32#64 by bv_omega]
    rw [show (e.sretPtr + (8 : BitVec 64)) + (8 : BitVec 64) =
          e.sretPtr + 16#64 by bv_omega]
    ir_sep_rw [hmerge32]
    ir_sep_apply (pack_pqxdh_copy_err m.Block e.sretPtr tag
      (speTagBaseWord + BitVec.ofNat 64 tag) w1 pad4
      (leBytes64 1568#64 ++ mid24) tail48 err e.hsret104 hpad4
      (by simp [hmid24]) htail48 rfl hcopy hmatch hne23)
    exact IRReachesExit.conseq (by sep_frame)
      (pqxdh_mut_b58_dealloc_ret e
        (R := ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error err) ∗
          e.paramsOwn ∗ e.ctBoxOwn)
        hsecNe (Entails.trans (by sep_perm) (e.hret_err err pa sa heval hpa hsa)))

/-- `B6 [sretPtr] → B7 → B60`: non-canonical key error
(`invalidMessage .preKey .decryptionFailed`). -/
theorem pqxdh_mut_b6_not_canonical
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl)
    (heval : acceptRes = .error (.invalidMessage .preKey .decryptionFailed)) :
    PqxdhMutReaches e 6 [.i64 e.sretPtr]
      (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
        e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap e.physAvail e.slotsAvail) := by
  ir_enter; ir_call rustNoAllocShimSpec; ir_steps
  have h28_le := malloc28_le_pqxdhAcceptNeed
  ir_call (rdlAllocSpec m.Heap m.Block e.physAvail e.slotsAvail m.mallocStackNeed) with buf28
  · ir_pure_left ⟨hbufNe, _, _, hbufBnd⟩; ir_steps
    ir_branch hoom
    · exfalso; simp [hbufNe] at hoom
    · ir_enter
      ir_sep_apply (intro_ro_invalidBaseKey_atoms hro400 hro4d0)
      ir_pure_left ⟨hro1Bnd, hro2Bnd⟩
      rw [pqxdhAcceptCallees_symAddr_11]
      ir_sep_apply (split_sret104_not_can e.sretPtr)
      let a400 := lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
      have hro1_28 : a400.bytes.length = 28 := by decide
      have hro1_sp : ptsTo (pl.atomAddr a400.id) .discarded a400.bytes ⊢
          ptsTo (pl.atomAddr a400.id) .discarded (a400.bytes.take 16) ∗
          ptsTo (pl.atomAddr a400.id + 12#64) .discarded (a400.bytes.drop 12) := by
        refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono ?_ ?_)
        · conv_lhs => rw [← List.take_append_drop 16 a400.bytes]
          rw [ptsTo_append (by simp [hro1_28])]; exact sepConj_elim_left _ _
        · conv_lhs => rw [← List.take_append_drop 12 a400.bytes]
          rw [ptsTo_append (by simp [hro1_28]), show (a400.bytes.take 12).length = 12 by simp [hro1_28]]
          exact AtomSep.sepConj_elim_right _ _
      ir_sep_apply hro1_sp
      ir_sep_apply (uninit_split buf28 16 12 (by decide))
      ir_steps; rw [pqxdhAcceptCallees_symAddr_12]; ir_steps
      set w0 := word128OfBytesLE (a400.bytes.take 16) 0
      set w1 := word128OfBytesLE (a400.bytes.drop 12) 0
      ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
      ir_materialize_uninit (e.sretPtr + 41#64), tail15, htail15
      ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
      ir_enter; ir_ret
      · set strBs := (leBytes128 w0).take 12 ++ leBytes128 w1
        have hstr28 : strBs.length = 28 := by simp [strBs, AtomSep.Pure.leBytes128_length]
        have hcst4d0 : leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) =
            leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64 := by decide
        have hmerge28 : ptsTo buf28 .full ((leBytes128 w0).take 12) ∗
            ptsTo (buf28 + 12#64) .full (leBytes128 w1) ⊢ ptsTo buf28 .full strBs := by
          have hl12 : ((leBytes128 w0).take 12).length = 12 := by
            simp [AtomSep.Pure.leBytes128_length]
          rw [show strBs = (leBytes128 w0).take 12 ++ leBytes128 w1 from rfl,
              ptsTo_append (by rw [hl12, AtomSep.Pure.leBytes128_length]; decide), hl12]
          exact Entails.rfl
        have hpack :
            (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
              ptsTo (e.sretPtr + 8#64) .full
                (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
              ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
              ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
              ptsToU8 (e.sretPtr + 40#64) .full 3#8 ∗
              ptsTo (e.sretPtr + 41#64) .full tail15 ∗
              ptsTo (e.sretPtr + 56#64) .full tail48 ∗
              ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
            PqxdhAcceptResultOwn m.Block e.sretPtr .full
              (.error (.invalidMessage .preKey .decryptionFailed)) := by
          rw [hcst4d0]; dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
          refine Entails.trans ?_ (sepExists_intro _ pad4)
          refine Entails.trans ?_ (sepExists_intro _ tail48)
          rw [pure_eq_emp ⟨e.hsret104, hpad4, htail48⟩, emp_sepConj]
          have hspe :
              (ptsTo (e.sretPtr + 8#64) .full
                  (leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64) ∗
                ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
                ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
                ptsToU8 (e.sretPtr + 40#64) .full 3#8 ∗
                ptsTo (e.sretPtr + 41#64) .full tail15 ∗
                ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
              ∃ₛ rv : SpeRuntimeVal,
                ⌜SpeMatchesModel rv (.invalidMessage .preKey .decryptionFailed)⌝ ∗
                SignalProtocolErrorValOwn m.Block (e.sretPtr + 8#64) .full rv := by
            refine Entails.trans ?_
              (sepExists_intro _ (.withString 24 strBs (3#8 :: tail15)))
            dsimp only [SignalProtocolErrorValOwn, SpeMatchesModel]
            rw [pure_eq_emp (⟨strBs, tail15, htail15, rfl⟩ :
                  ∃ s t, t.length = 15 ∧
                    SpeRuntimeVal.withString 24 strBs (3#8 :: tail15) =
                      .withString 24 s (LibsignalBinary.Proofs.Protocol.DefsLayout.messageTypeByte
                        .preKey :: t)),
                emp_sepConj,
                pure_eq_emp ⟨by have := e.hsret104; bv_omega, by decide, by simp [htail15]⟩,
                emp_sepConj]
            have hvec : (ptsToU64 (e.sretPtr + 16#64) .full 28#64 ∗
                ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
                ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
                ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
                RustVecU8Own m.Block (e.sretPtr + 16#64) .full strBs := by
              dsimp only [RustVecU8Own, RustVecU8CapOwn]
              refine Entails.trans ?_ (sepExists_intro _ 28)
              refine Entails.trans ?_ (sepExists_intro _ buf28)
              simp only [hstr28, show ¬(28 = 0) by decide, ↓reduceIte,
                Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
              rw [pure_eq_emp ⟨by have := e.hsret104; bv_omega, Nat.le_refl 28,
                by decide, hbufNe, hbufBnd⟩, emp_sepConj]; sep_perm
            rw [ptsTo_append (addr := e.sretPtr + 8#64) (bs1 := leBytes64 _)
                  (bs2 := leBytes64 28#64) (by simp),
                show (leBytes64 (speTagBaseWord + 24#64)).length = 8 by simp,
                show (e.sretPtr + 8#64) + 8#64 = e.sretPtr + 16#64 by bv_omega,
                show (3#8 :: tail15) = [3#8] ++ tail15 from rfl,
                ptsTo_append (addr := (e.sretPtr + 8#64) + 32#64)
                  (bs1 := [3#8]) (bs2 := tail15) (by simp [htail15]),
                show ([3#8] : List (BitVec 8)).length = 1 from rfl,
                show (e.sretPtr + 8#64) + 32#64 = e.sretPtr + 40#64 by bv_omega,
                show (e.sretPtr + 40#64) + 1#64 = e.sretPtr + 41#64 by bv_omega]
            change (ptsToU64 (e.sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
                ptsToU64 (e.sretPtr + 16#64) .full 28#64) ∗ _ ⊢ _
            sep_rw [hvec]; sep_frame
          rw [show e.sretPtr + 56#64 = e.sretPtr + 0x38#64 from rfl]
          sep_rw [hspe]; sep_frame
        sep_rw [hmerge28, hpack]
        have hres := e.hret_err (.invalidMessage .preKey .decryptionFailed)
          (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28)
          heval (by omega) (by omega)
        sep_rw [hres]
        exact Entails.trans (by sep_perm : _ ⊢ (tailPost [] ∗ ptsToUninit (e.ab 0) 4856) ∗ _)
          (Entails.trans (sepConj_elim_left _ _) e.hpost_of_tail)
  · exact ⟨by decide, by decide, by decide, by decide,
      Nat.le_trans h28_le.1 e.hpa0, Nat.le_trans h28_le.2 e.hsa0⟩

/-- `B37..B40`: ciphertext header validation (`b0 = 8#8`, `length = 1569`,
`kpkSec.length = 3168`) handing off to `hb41` at `B41` or returning via
`B57 → B58 → B59 → B60`. -/
theorem pqxdh_mut_b37_ct_stage
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {secPre : List (BitVec 8)} {pa sa : Nat}
    (hsecNe : secBuf ≠ 0#64) (hsecPre_le : secPre.length ≤ e.secCap)
    (hctErr : e.ctErrOk)
    (hpa_end : e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32)
    (hsa_end : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32)
    (hb41 : ∀ (ctPtr : BitVec 64) (ctRest : List (BitVec 8)),
      e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
      ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
      PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
        (e.b41State secBuf ctPtr secPre ctRest pa sa)) :
    PqxdhMutReaches e 37 [.i64 e.paramsPtr, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit (e.ab 0 + 24#64) 4832 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
          (e.secCap - secPre.length) ∗
        m.Block secBuf e.secCap ∗ e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa sa) := by
  have hforget_sec :
      (ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length)
          (e.secCap - secPre.length)) ⊢ |==> ptsToUninit secBuf e.secCap := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full secBuf secPre)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    simpa [Nat.add_sub_of_le hsecPre_le] using
      uninit_merge secBuf secPre.length (e.secCap - secPre.length)
        (by rcases e.hsecCap with hc | hc <;> omega)
  ir_enter
  dsimp only [PqxdhMutEnv.paramsOwn, PqxdhMutEnv.ctBoxOwn,
    RecipientParamsOwn, RustBoxSliceOwn]
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  ir_exists ctPtr; ir_pure_left ⟨hctBox16, hctLt63, hctNe, hctBnd⟩
  ir_steps
  have hrepackPar := pqxdh_repack_params_outer m.Block e.paramsPtr e.ctBoxPtr
    e.dqP e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
    pad6 e.ourOpkKp e.selfSess hpar304 hpad6
  cases hct : e.ctBs with
  | nil =>
    ir_branch hlen0
    · ir_enter
      ir_sep_apply (forget_u64 (e.ab 0 + 16#64) (BitVec.ofNat 64 secPre.length))
      ir_sep_apply hforget_sec
      ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
      ir_sep_apply hrepackPar
      ir_sep_apply (show (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 0#64) ⊢ e.ctBoxOwn by
        dsimp only [PqxdhMutEnv.ctBoxOwn, RustBoxSliceOwn]; rw [hct]
        refine Entails.trans ?_ (sepExists_intro _ ctPtr)
        simp only [List.length_nil, ↓reduceIte]
        exact pure_sepConj_intro_left
          ⟨hctBox16, by decide, hctNe, by rw [hct] at hctBnd; exact hctBnd⟩ (by sep_frame))
      rw [show (9223372036854775815#64 : BitVec 64) = speTagBaseWord + 7#64 by decide]
      exact IRReachesExit.conseq (by sep_frame)
        (pqxdh_mut_b57_ct_err e hsecNe (hctErr.1 hct) (by decide) (by decide)
          (fun _ h => h) (by omega) (by omega))
    · exfalso; simp at hlen0
  | cons b0 ctRest =>
    have hct_nz : (b0 :: ctRest).length ≠ 0 := by simp
    have hct_lt64 : (b0 :: ctRest).length < 2 ^ 64 := by rw [hct] at hctLt63; omega
    ir_branch hlen0
    · exfalso; simp only [beq_iff_eq] at hlen0
      have ht := congrArg BitVec.toNat hlen0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hct_lt64] at ht; simp at ht
    · simp only [hct_nz, ↓reduceIte]
      have hsplit_b0 := pqxdh_split_cons ctPtr e.dqCt b0 ctRest
        (by rw [hct] at hctBnd; simp only [List.length_cons] at hctBnd; omega)
      have hrepackCt :
          (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
            ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 (b0 :: ctRest).length) ∗
            ptsTo ctPtr e.dqCt (b0 :: ctRest) ∗
            (if e.dqCt = .full then m.Block ctPtr (b0 :: ctRest).length else emp)) ⊢
          e.ctBoxOwn := by
        dsimp only [PqxdhMutEnv.ctBoxOwn]; rw [hct]
        exact pqxdh_repack_box m.Block e.ctBoxPtr ctPtr e.dqCt (b0 :: ctRest)
          hctBox16 (by rw [hct] at hctLt63; exact hctLt63) hctNe
          (by rw [hct] at hctBnd; exact hctBnd) hct_nz
      ir_enter; ir_sep_rw [hsplit_b0]; ir_steps
      by_cases hb0 : b0 = 8#8
      · subst hb0
        ir_branch hne8
        · exfalso; revert hne8; decide
        · ir_enter
          by_cases hlen1569 : (8#8 :: ctRest).length = 1569
          · rw [show BitVec.ofNat 64 (8#8 :: ctRest).length = 0x621#64 by rw [hlen1569]]
            ir_branch hne1569
            · exfalso; revert hne1569; decide
            · ir_enter
              dsimp only [KemKeyPairOwn]; ir_pure_left ⟨hkem, hkpkPub, hkpkSec⟩
              have hboxS := open_rust_box_nz (mBlock := m.Block)
                (boxPtr := (e.paramsPtr + 0xc0#64) + 16#64) (dq := e.dqP) hkpkSec (by decide)
              ir_sep_apply hboxS
              ir_exists kpkSecPtr; ir_pure_left ⟨hkSecBox, hkSecLt63, hkSecNe, hkSecBnd⟩
              simp only [BitVec.add_assoc] at hkSecBox ⊢
              ir_steps
              ir_branch hne3168
              · exfalso; revert hne3168; decide
              · have hctRestLen : ctRest.length = 1568 := by
                  simp only [List.length_cons] at hlen1569; omega
                ir_sep_rw [← hsplit_b0]
                have hboxK := pqxdh_repack_box m.Block (e.paramsPtr + 208#64)
                  kpkSecPtr e.dqP e.kpkSec hkSecBox (by omega) hkSecNe (by omega) (by omega)
                simp only [BitVec.add_assoc, BitVec.reduceAdd, hkpkSec] at hboxK
                ir_sep_apply hboxK
                have hkemP := pqxdh_repack_kem m.Block (e.paramsPtr + 0xc0#64) e.dqP
                  e.kpkPub e.kpkSec hkem hkpkPub hkpkSec
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkemP
                ir_sep_apply hkemP; ir_sep_apply hrepackPar; rw [hlen1569]
                exact IRReachesExit.conseq (by dsimp only [PqxdhMutEnv.b41State]; sep_frame)
                  (hb41 ctPtr ctRest hct hctRestLen hctBox16 hctNe
                    (by rw [hct, hlen1569] at hctBnd; exact hctBnd))
          · have hne_bv : BitVec.ofNat 64 (8#8 :: ctRest).length ≠ 0x621#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hct_lt64] at ht; exact hlen1569 ht
            ir_branch_bv hne1569
            · ir_enter; ir_sep_rw [← hsplit_b0]
              ir_sep_apply (forget_u64 (e.ab 0 + 16#64) (BitVec.ofNat 64 secPre.length))
              ir_sep_apply hforget_sec
              ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
              ir_sep_apply hrepackPar; ir_sep_apply hrepackCt
              rw [show ((8#64 &&& 281474976710655#64 |||
                    9223372036854775808#64) + 26#64 : BitVec 64) =
                    speTagBaseWord + 34#64 by decide]
              exact IRReachesExit.conseq (by sep_frame)
                (pqxdh_mut_b57_ct_err e hsecNe (hctErr.2.2 ctRest hct hlen1569)
                  (by decide) (by decide) (fun _ h => h) (by omega) (by omega))
            · exfalso; exact hne_bv (by simpa [bne] using hne1569)
      · have hne8_bv : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0) ≠ 8#64 := by
          intro heq; apply hb0
          have ht := congrArg (BitVec.truncate 8) heq; simpa using ht
        ir_branch_bv hne8
        · ir_enter; ir_sep_rw [← hsplit_b0]
          ir_sep_apply (forget_u64 (e.ab 0 + 16#64) (BitVec.ofNat 64 secPre.length))
          ir_sep_apply hforget_sec
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
          ir_sep_apply hrepackPar; ir_sep_apply hrepackCt
          rw [show (9223372036854775839#64 : BitVec 64) = speTagBaseWord + 31#64 by decide]
          exact IRReachesExit.conseq (by sep_frame)
            (pqxdh_mut_b57_ct_err e hsecNe (hctErr.2.1 b0 ctRest hct hb0)
              (by decide) (by decide) (fun _ h => h) (by omega) (by omega))
        · exfalso; exact hne8_bv (by simpa [bne] using hne8)

/-- `B44 → B45 → B46 → B59 → B60`: HKDF-expand, sret-pack, reclaim stack,
dealloc `secBuf`, return. -/
private theorem pqxdh_mut_b44_to_ret {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost exitHook)
    {secBuf : BitVec 64} {pa' sa' : Nat} {sec bufPad prk hmacBs : List (BitVec 8)}
    (hsecNe : secBuf ≠ 0#64)
    (hbufPad : bufPad.length = 63 - ([] : List (BitVec 8)).length % 64)
    (hprk : prk = hkdfExtractRawBytes F none sec)
    (hhmac : hmacBs = hmacSha256Bytes F prk [] bufPad)
    (heval_eq : acceptRes = .ok (pqxdhDeriveKeys F sec))
    (hret_ok : (ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
      e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa' sa') ⊢ tailPost []) :
    PqxdhMutReaches e 44
      [.v128 (word128OfBytesLE hmacBs 32), .v128 (word128OfBytesLE hmacBs 0),
       .i64 96#64, .i64 e.sretPtr, .i64 (BitVec.ofNat 64 e.secCap), .i64 secBuf]
      (ctx ∗
        PqxdhHmacStage (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          (e.ab 0) hmacBs ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf e.secCap ∗
        m.Block secBuf e.secCap ∗ e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa' sa') := by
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
  ir_call (hkdfExpandMultiInfoSpec F (m.Heap pa' sa')
    (e.ab 0 + 3192#64) (e.ab 0 + 24#64)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (e.ab 0 + 4760#64) .full .full .discarded prk pqxdhInfoBytes 96)
  · set okm := hkdfExpand F prk pqxdhInfoBytes 96
    have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
    ir_sep_apply (forget_u64 (e.ab 0 + 24#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id))
    ir_sep_apply (forget_u64 (e.ab 0 + 32#64) 46#64)
    ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
    have hfh9 := pqxdh_forget_hmac144_9 (e.ab 0 + 56#64) hmacBs
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfh9
    ir_sep_apply hfh9
    have hfh6 := pqxdh_forget_hmacAt_split6 F (e.ab 0 + 3192#64) prk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfh6
    ir_sep_apply hfh6
    ir_sep_rw [split_okm96 (e.ab 0 + 4760#64) okm hokm96]
    ir_sep_rw [split_sret104 e.sretPtr]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show (8 + 8 : Nat) = 16 from rfl]
    ir_steps; ir_enter; ir_steps
    ir_branch h192z
    · exfalso; rcases e.hsecCap with hc | hc <;> rw [hc] at h192z <;> revert h192z <;> decide
    · ir_enter
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_alloca_reclaim (e.ab 0) 4856
        [24, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2992,
         16, 16, 16, 16, 16, 16, 48, 1424, 16, 16, 16, 16, 16, 16]
      ir_sep_apply (pack_sret_ok m.Block e.sretPtr F sec okm rfl e.hsret104)
      rw [← heval_eq]
      exact IRReachesExit.conseq (by sep_frame)
        (pqxdh_mut_b59_dealloc_ret e
          (R := ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
            e.paramsOwn ∗ e.ctBoxOwn ∗
            ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
              .discarded pqxdhInfoBytes)
          hsecNe (Entails.trans (by sep_cancel) hret_ok))
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide,
      by have := e.hab_bnd; have := e.hab_mod16; bv_omega,
      e.ab0_bnd 3192 144 (by decide), e.ab0_bnd 24 16 (by decide), hinfoBnd,
      by decide, e.ab0_bnd 4760 96 (by decide)⟩

private theorem pqxdh_mut_b43_to_ret {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost exitHook)
    {secBuf ssBuf : BitVec 64} {pa' sa' : Nat}
    {secPre kBs cBs ss : List (BitVec 8)}
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hssNe : ssBuf ≠ 0#64)
    (hkLen : kBs.length = 3168) (hcLen : cBs.length = 1568)
    (hss32 : ss.length = 32)
    (hsecLen_or : secPre.length = e.secCap - 64 ∨ secPre.length = e.secCap - 32)
    (heval_eq : acceptRes = .ok (pqxdhDeriveKeys F (secPre ++ ss)))
    (hret_ok : (ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
      e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa' sa') ⊢ tailPost []) :
    PqxdhMutReaches e 43
      [.i64 ssBuf, .i64 (BitVec.ofNat 64 secPre.length), .i64 e.sretPtr,
       .i64 (BitVec.ofNat 64 e.secCap)]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsTo (e.ab 0 + 24#64) .full kBs ∗
        ptsTo (e.ab 0 + 3192#64) .full cBs ∗
        ptsTo (e.ab 0 + 4760#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
        ptsTo (e.ab 0 + 4776#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
        ptsToUninit (e.ab 0 + 4792#64) 64 ∗
        ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) ∗
        ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
        m.Block ssBuf 32 ∗ ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ∗
        m.Block secBuf e.secCap ∗ e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa' sa') := by
  ir_enter
  have hsp_sec_tail :
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) =
      (ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) 16 ∗
        ptsToUninit ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) 16 ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32))
          (e.secCap - 32 - secPre.length)) := by
    have hadd : ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) + 16#64 =
        secBuf + BitVec.ofNat 64 (secPre.length + 32) := by
      rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
        rw [hc] at h <;> rw [h] <;> bv_omega
    rw [show e.secCap - secPre.length = 16 + (16 + (e.secCap - 32 - secPre.length)) by
          rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;> omega,
        ptsToUninit_add (addr := secBuf + BitVec.ofNat 64 secPre.length)
          (m := 16) (n := 16 + (e.secCap - 32 - secPre.length))
          (by rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;> omega),
        ptsToUninit_add (addr := (secBuf + BitVec.ofNat 64 secPre.length) + 16#64)
          (m := 16) (n := e.secCap - 32 - secPre.length)
          (by rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;> omega),
        hadd]
  ir_sep_rw [hsp_sec_tail]; ir_steps
  ir_sep_apply (pqxdh_forget_ss_pair ssBuf ss)
  ir_call (freeBlockNoRefundSpec m.Heap m.Block ssBuf 32 pa' sa' m.freeStackNeed)
  · ir_sep_apply (pqxdh_prep_hkdf_extract_stk (e.ab 0) kBs cBs ss hkLen hcLen)
    ir_sep_apply (pqxdh_merge_sec_ss secBuf secPre ss
      (by rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;> omega) hss32)
    ir_steps; ir_undef uSalt
    ir_sep_apply (show ctx ⊢ ctx ∗ HkdfSaltMem 0#64 .full none by
      dsimp only [HkdfSaltMem]; sep_perm)
    have hsec_len_eq : BitVec.ofNat 64 secPre.length + 32#64 =
        BitVec.ofNat 64 (secPre ++ ss).length := by
      rw [List.length_append, hss32]
      rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
        rw [hc] at h <;> rw [h] <;> rfl
    ir_call (hkdfExtractSpec F (m.Heap pa' sa') (e.ab 0 + 24#64)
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
      ir_sep_apply (forget_ptsTo secBuf (secPre ++ ss) (secPre.length + 32)
        (by rw [List.length_append, hss32]))
      ir_sep_apply (uninit_merge secBuf (secPre.length + 32)
        (e.secCap - 32 - secPre.length)
        (by rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;> omega))
      rw [show secPre.length + 32 + (e.secCap - 32 - secPre.length) = e.secCap by
        rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;> omega]
      ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 e.secCap))
      ir_sep_apply (forget_u64 (e.ab 0 + 8#64) secBuf)
      ir_sep_apply (forget_u64 (e.ab 0 + 16#64) (BitVec.ofNat 64 secPre.length))
      ir_sep_apply (uninit_merge (e.ab 0) 8 8 (by decide))
      ir_sep_apply (uninit_merge (e.ab 0) 16 8 (by decide))
      ir_steps; rw [pqxdhAcceptCallees_symAddr_13]
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc,
        show BitVec.zeroExtend 64 96#32 = 96#64 from rfl,
        show BitVec.zeroExtend 64 46#32 = 46#64 from rfl,
        show (16 + 8 : Nat) = 24 from rfl]
      exact IRReachesExit.conseq (by dsimp only [PqxdhHmacStage]; sep_frame)
        (pqxdh_mut_b44_to_ret e hsecNe hbufPad rfl rfl heval_eq hret_ok)
    · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact ⟨rfl, rfl, rfl, hsec_len_eq,
        by have := e.hab_bnd; have := e.hab_mod16; bv_omega,
        e.ab0_bnd 24 176 (by decide),
        by rw [List.length_append, hss32]
           rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
             simp only [hc] at h hsecBnd ⊢ <;> omega,
        by rw [List.length_append, hss32]
           rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
             simp only [hc] at h hsecBnd ⊢ <;> omega⟩

/-- Post-decapsulation ML-KEM + HKDF-extract + HKDF-expand stage
(`B41..B46 → B59 → B60`) parameterized by arbitrary `acceptRes` and `e.secCap`. -/
theorem pqxdh_mut_b41_to_ret {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (e : PqxdhMutEnv ctx m acceptRes (pqxdhMutDp kyberDecaps)
      (pqxdhMutEp F m) (pqxdhMutXp F m) post tailPost exitHook)
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    {secBuf ctPtr : BitVec 64} {pa sa : Nat} {secPre ctRest : List (BitVec 8)}
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hct : e.ctBs = 8#8 :: ctRest) (hct1568 : ctRest.length = 1568)
    (hctBox16 : e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hctNe : ctPtr ≠ 0#64) (hctBnd : ctPtr.toNat + 1569 ≤ 2 ^ 64)
    (hsecLen_or : secPre.length = e.secCap - 64 ∨ secPre.length = e.secCap - 32)
    (heval_ok : acceptRes =
      .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest)))
    (hterm : Kyber1024DecapsTerminates e.kpkSec)
    (hp32 : mallocPhysCost 32 ≤ pa) (hs32 : mallocSlotsCost 32 ≤ sa)
    (hret_ok : (ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full acceptRes ∗
      e.paramsOwn ∗ e.ctBoxOwn ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) ⊢ tailPost []) :
    PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
      (e.b41State secBuf ctPtr secPre ctRest pa sa) := by
  dsimp only [PqxdhMutEnv.b41State]
  ir_enter
  dsimp only [PqxdhMutEnv.paramsOwn, RecipientParamsOwn]
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  dsimp only [KemKeyPairOwn]; ir_pure_left ⟨hkem, hkpkPub, hkpkSec⟩
  have hboxS := open_rust_box_nz (mBlock := m.Block)
    (boxPtr := (e.paramsPtr + 0xc0#64) + 16#64) (dq := e.dqP) hkpkSec (by decide)
  ir_sep_apply hboxS
  ir_exists kpkSecPtr; ir_pure_left ⟨hkSecBox, hkSecLt63, hkSecNe, hkSecBnd⟩
  simp only [BitVec.add_assoc] at hkSecBox ⊢
  rcases hk_eq : e.kpkSec with _ | ⟨k0, kTail⟩
  · simp [hk_eq] at hkpkSec
  rcases hct_eq : ctRest with _ | ⟨c0, cTail⟩
  · simp [hct_eq] at hct1568
  have hkTail3167 : kTail.length = 3167 := by rw [hk_eq] at hkpkSec; simpa using hkpkSec
  have hcTail1567 : cTail.length = 1567 := by rw [hct_eq] at hct1568; simpa using hct1568
  have hsp_kpk := pqxdh_split_cons kpkSecPtr e.dqP k0 kTail (by omega)
  have hsp_ct := pqxdh_split_cons2 ctPtr e.dqCt 8#8 c0 cTail (by omega)
  ir_sep_rw [hsp_kpk]; ir_sep_rw [hsp_ct]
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
      have hm_kpk := (pqxdh_split_cons (e.ab 0 + 24#64) .full k0 kTail (by omega)).symm
      have hm_ct := (pqxdh_split_cons (e.ab 0 + 3192#64) .full c0 cTail (by omega)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm_kpk hm_ct
      ir_sep_rw [hm_kpk]; ir_sep_rw [hm_ct]
      ir_sep_rw [← hsp_kpk]; ir_sep_rw [← hsp_ct]
      have hboxK : (ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecPtr ∗
          ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
          ptsTo kpkSecPtr e.dqP (k0 :: kTail) ∗
          (if e.dqP = .full then m.Block kpkSecPtr 3168 else emp)) ⊢
          RustBoxSliceOwn m.Block (e.paramsPtr + 208#64) e.dqP e.kpkSec := by
        rw [hk_eq]
        simpa only [BitVec.add_assoc, BitVec.reduceAdd, List.length_cons, hkTail3167] using
          pqxdh_repack_box m.Block (e.paramsPtr + 208#64) kpkSecPtr e.dqP (k0 :: kTail)
            hkSecBox (by simp [hkTail3167]) hkSecNe (by simp [hkTail3167]; omega) (by simp)
      ir_sep_apply hboxK
      have hkemP := pqxdh_repack_kem m.Block (e.paramsPtr + 0xc0#64) e.dqP
        e.kpkPub e.kpkSec hkem hkpkPub hkpkSec
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkemP
      ir_sep_apply hkemP
      ir_sep_apply (pqxdh_repack_params_outer m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec pad6
        e.ourOpkKp e.selfSess hpar304 hpad6)
      have hboxCt : (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: c0 :: cTail) ∗
          (if e.dqCt = .full then m.Block ctPtr 1569 else emp)) ⊢ e.ctBoxOwn := by
        dsimp only [PqxdhMutEnv.ctBoxOwn]; rw [hct, hct_eq]
        simpa only [List.length_cons, hcTail1567,
          show (1567 + 1 + 1 : Nat) = 1569 from rfl] using
          pqxdh_repack_box m.Block e.ctBoxPtr ctPtr e.dqCt (8#8 :: c0 :: cTail)
            hctBox16 (by simp [hcTail1567]) hctNe (by simp [hcTail1567]; omega) (by simp)
      ir_sep_apply hboxCt
      ir_call (abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
          (e.ab 0 + 24#64) (e.ab 0 + 3192#64) (e.ab 0 + 4760#64)
          .full .full (k0 :: kTail) (c0 :: cTail)))
      · set ss := kyberDecaps (k0 :: kTail) (c0 :: cTail)
        have hss32 : ss.length = 32 :=
          hdecapsLen _ _ (by simp [hkTail3167]) (by simp [hcTail1567])
        ir_call rustNoAllocShimSpec; ir_steps
        ir_call (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed) with ssBuf
        · ir_pure_left ⟨hssNe, _, _, hssBnd⟩; ir_steps
          ir_branch hoom
          · exfalso; simp [hssNe] at hoom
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
            · exfalso
              rcases e.hsecCap with hc | hc <;> rcases hsecLen_or with h | h <;>
                rw [hc] at h hls <;> rw [h] at hls <;> revert hls <;> decide
            · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
                show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
              have heval_eq : acceptRes = .ok (pqxdhDeriveKeys F (secPre ++ ss)) := by
                rw [heval_ok, hk_eq, hct_eq]
              exact IRReachesExit.conseq (by sep_frame)
                (pqxdh_mut_b43_to_ret e hsecNe hsecBnd hssNe
                  (by simp [hkTail3167]) (by simp [hcTail1567]) hss32
                  hsecLen_or heval_eq hret_ok)
        · exact ⟨by decide, by decide, by decide, by decide, hp32, hs32⟩
      · exact ⟨_, _, _, _, _, _, _, rfl⟩
      · exact ⟨rfl, rfl, rfl, by simp [hkTail3167], by simp [hcTail1567],
          by rw [← hk_eq]; exact hterm,
          e.ab0_bnd 24 3168 (by decide), e.ab0_bnd 3192 1568 (by decide),
          e.ab0_bnd 4760 32 (by decide)⟩
    · exact ⟨by rw [hcTail1567]; rfl, e.ab0_bnd 3193 1567 (by decide), by bv_omega⟩
  · exact ⟨by rw [hkTail3167]; rfl, e.ab0_bnd 25 3167 (by decide), by bv_omega⟩

/-! ## 5. Shared `pqxdhNo31IR` Graph & `B9..B30` (`DH2`/`DH3`) Stage -/

/-- `pqxdhAcceptIR` with block `31` stubbed by `deadBlock`, shared across
`Bug02Accept` (`ourOpkKp = none`, `secCap = 160`) and `Bug03And31Accept`
(`secCap = 192`). -/
def pqxdhNo31IR : IRFn :=
  { pqxdhAcceptIR with blocks := pqxdhAcceptIR.blocks.set 31 deadBlock }

/-- Closed tail block region containing `6, 15, 32, 37, 41` and disjoint from
both patched blocks `0` (`Bug03`) and `31` (`Bug31`). -/
def isTailBlock (b : Nat) : Bool :=
  b == 6 || b == 7 || (15 ≤ b && b ≤ 25) || (32 ≤ b && b ≤ 34) ||
    (37 ≤ b && b ≤ 60) || b == 64 || b == 66 || b == 67

private theorem isTailBlock_closed_check :
    pqxdhAcceptIR.blocks.zipIdx.all (fun p =>
      if isTailBlock p.2 then (termSuccs p.1.term).all isTailBlock else true) =
      true := by
  decide +kernel

theorem isTailBlock_closed (b : Nat) (blk : BasicBlock)
    (hb : isTailBlock b = true) (hblk : pqxdhAcceptIR.blocks[b]? = some blk)
    (b' : Nat) (hsucc : b' ∈ termSuccs blk.term) :
    isTailBlock b' = true := by
  have hmem : (blk, b) ∈ pqxdhAcceptIR.blocks.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hblk
  have hok := List.all_eq_true.mp isTailBlock_closed_check (blk, b) hmem
  simp only [hb, ↓reduceIte] at hok
  exact List.all_eq_true.mp hok b' hsucc

theorem tail_transfer_to_no31 {callees : CalleeEnv}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    {bid : Nat} {args : List Val} {P : SepProp}
    (hTail : isTailBlock bid = true)
    (h : IRReachesExit pqxdhAcceptIR callees ab post tailPost exitHook
      bid args P) :
    IRReachesExit pqxdhNo31IR callees ab post tailPost exitHook bid args P := by
  refine irReachesExit_map_fn (fn1 := pqxdhAcceptIR) (fn2 := pqxdhNo31IR)
    (fun b => isTailBlock b = true) rfl ?_ isTailBlock_closed hTail h
  intro b hb
  have hne31 : b ≠ 31 := by intro h31; subst h31; simp [isTailBlock] at hb
  exact (List.getElem?_set_ne (Ne.symm hne31)).symm

/-- Entry state handed to `b31Hook` at block `31` when `ourOpkKp = some opk`. -/
def B31PreState
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (opk : KeyPair) (secBuf : BitVec 64) (secPre pad6 : List (BitVec 8))
    (pa4 sa4 : Nat) : SepProp :=
  ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
  ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
  ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
  ptsToUninit (e.ab 0 + 24#64) 24 ∗
  ptsToUninit (e.ab 0 + 48#64) 4808 ∗
  ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPre ∗
  ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) 64 ∗
  m.Block secBuf e.secCap ∗
  PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
  PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk ∗
  PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
  PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey ∗
  PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
  PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
  KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
  ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
  ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 1#8 ∗
  PublicKeyAt ((e.paramsPtr + 0xe8#64) + 1#64) e.dqP opk.publicKey ∗
  PrivateKeyAt (((e.paramsPtr + 0xe8#64) + 1#64) + 32#64) e.dqP opk.privateKey ∗
  ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
  ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
  e.ctBoxOwn ∗ m.Heap pa4 sa4

private theorem pqxdh_mut_b14_to_b31
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {secPrev pad6 : List (BitVec 8)} {pa3 sa3 : Nat}
    (hpar304 : e.paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hprevLen : secPrev.length = e.secCap - 96)
    (hpa3_lb : e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 ≤ pa3)
    (hsa3_lb : e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 ≤ sa3)
    (heval_dh3 : (e.dh3 == List.replicate 32 0#8) = true →
      acceptRes = .error .invalidKeyAgreement)
    (hctErr : (e.dh3 == List.replicate 32 0#8) = false → e.ourOpkKp = none → e.ctErrOk)
    (b31Hook : Nat → List Val → SepProp → Prop)
    (hb31_ok : ∀ opk, e.ourOpkKp = some opk → (e.dh3 == List.replicate 32 0#8) = false →
      b31Hook 31 [.i64 e.paramsPtr, .i64 e.sretPtr]
        (B31PreState e opk secBuf (secPrev ++ e.dh3) pad6
          (pa3 - mallocPhysCost 32) (sa3 - mallocSlotsCost 32)))
    (hb41 : (e.dh3 == List.replicate 32 0#8) = false → e.ourOpkKp = none →
      ∀ (ctPtr : BitVec 64) (ctRest : List (BitVec 8)),
        e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
        e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
        ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
        PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
          (e.b41State secBuf ctPtr (secPrev ++ e.dh3) ctRest
            (pa3 - mallocPhysCost 32) (sa3 - mallocSlotsCost 32))) :
    IRReachesExit pqxdhNo31IR (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost (fun b a P => b31Hook b a P ∨ exitHook b a P)
      14 [.i64 e.paramsPtr, .i64 (BitVec.ofNat 64 secPrev.length),
          .i64 secBuf, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPrev.length) ∗
        ptsToUninit (e.ab 0 + 24#64) 24 ∗ ptsToUninit (e.ab 0 + 48#64) 4808 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secPrev ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrev.length) 96 ∗
        m.Block secBuf e.secCap ∗ e.unpackedParams pad6 ∗ e.ctBoxOwn ∗
        m.Heap pa3 sa3) := by
  let liftTail : ∀ {bid args P}, isTailBlock bid = true → PqxdhMutReaches e bid args P →
      IRReachesExit pqxdhNo31IR (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost (fun b a P => b31Hook b a P ∨ exitHook b a P) bid args P :=
    fun ht h => IRReachesExit.mono_exitHook (fun _ _ _ hx => Or.inr hx)
      (tail_transfer_to_no31 ht h)
  have hdh3_len : e.dh3.length = 32 := (x25519Ref _ _).toList_length
  have hpa3_32 : mallocPhysCost 32 ≤ pa3 := by
    have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
  have hsa3_32 : mallocSlotsCost 32 ≤ sa3 := by
    have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
  dsimp only [PqxdhMutEnv.unpackedParams]
  ir_enter
  ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
    (e.ab 0 + 24#64) (e.paramsPtr + 0x60#64) (e.paramsPtr + 0xa0#64)
    e.dqP e.dqP e.ourSpkKp.privateKey e.theirEk pa3 sa3))
  · by_cases hdh3z : (e.dh3 == List.replicate 32 0#8) = true
    · ir_sep_apply (open_curve_agree_err hdh3z)
      ir_exists pad15; ir_pure_left hpad15; ir_steps
      ir_branch hne3
      · exfalso; revert hne3; decide
      · ir_sep_apply (pqxdh_forget_dh_err_slots (e.ab 0) (BitVec.ofNat 64 secPrev.length) pad15)
        ir_sep_apply (forget_ptsTo secBuf secPrev secPrev.length rfl)
        ir_sep_apply (uninit_merge secBuf secPrev.length 96
          (by rcases e.hsecCap with hc | hc <;> omega))
        rw [show secPrev.length + 96 = e.secCap by rcases e.hsecCap with hc | hc <;> omega]
        ir_sep_apply (e.repack_unpacked hpar304 hpad6)
        exact IRReachesExit.conseq (by sep_frame)
          (liftTail (by decide) (pqxdh_mut_b15_dh_err e (by simp [hpad15]) hsecNe
            (heval_dh3 hdh3z)
            (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
            (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)))
    · have hdh3f : (e.dh3 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh3z
      ir_sep_apply (open_curve_agree_ok hdh3f)
      ir_exists dh3Buf; ir_pure_left ⟨hdh3Ne, hdh3Bnd⟩; ir_steps
      ir_branch hne3
      · ir_enter; ir_steps
        ir_branch hhi3
        · exfalso
          rcases e.hsecCap with hc | hc <;> rw [hc] at hprevLen hhi3 <;>
            rw [hprevLen] at hhi3 <;> revert hhi3 <;> decide
        · ir_enter
          ir_branch hdh3z'
          · exfalso; simp at hdh3z'
          · ir_enter
            ir_sep_apply (uninit_split (secBuf + BitVec.ofNat 64 secPrev.length) 32 64 (by decide))
            have hadd32 : (secBuf + BitVec.ofNat 64 secPrev.length) + (32 : BitVec 64) =
                secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length := by
              rw [List.length_append, hdh3_len]
              rcases e.hsecCap with hc | hc <;> rw [hc] at hprevLen <;>
                rw [hprevLen] <;> bv_omega
            rw [hadd32]
            ir_call (memcpyUninitSpec .full e.dh3)
            · ir_pure_left _; ir_steps
              ir_sep_apply (forget_ptsTo dh3Buf e.dh3 32 hdh3_len)
              set pa4 := pa3 - mallocPhysCost 32
              set sa4 := sa3 - mallocSlotsCost 32
              ir_call (freeBlockNoRefundSpec m.Heap m.Block dh3Buf 32 pa4 sa4 m.freeStackNeed)
              · ir_sep_apply (pqxdh_forget_dh_slot (e.ab 0) dh3Buf)
                ir_sep_apply (merge_sec_32 secBuf secPrev e.dh3
                  (by rcases e.hsecCap with hc | hc <;> omega) hdh3_len)
                have hlen_bv : BitVec.ofNat 64 secPrev.length + (32 : BitVec 64) =
                    BitVec.ofNat 64 (secPrev ++ e.dh3).length := by
                  rw [List.length_append, hdh3_len]
                  rcases e.hsecCap with hc | hc <;> rw [hc] at hprevLen <;>
                    rw [hprevLen] <;> rfl
                rw [hlen_bv]
                cases hopk : e.ourOpkKp with
                | none =>
                  dsimp only [OptKeyPairAt]; ir_exists pad64; ir_pure_left ⟨_, hpad64⟩
                  ir_steps
                  ir_branch hopk_eq
                  · exfalso; revert hopk_eq; decide
                  · ir_enter
                    have hopt := pqxdh_repack_opt_none e.paramsPtr e.dqP pad64 hpar304 hpad64
                    rw [← hopk] at hopt
                    simp only [BitVec.add_assoc]
                    ir_sep_apply hopt
                    ir_sep_apply (e.repack_unpacked hpar304 hpad6)
                    ir_sep_apply (uninit_merge_off (e.ab 0) 24 24 4808 (by decide))
                    have h64 : ptsToUninit (secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length) 64 =
                        ptsToUninit (secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length)
                          (e.secCap - (secPrev ++ e.dh3).length) := by
                      congr 1; rw [List.length_append, hdh3_len]
                      rcases e.hsecCap with hc | hc <;> omega
                    rw [h64]
                    exact IRReachesExit.conseq (by sep_frame)
                      (liftTail (by decide)
                        (pqxdh_mut_b37_ct_stage e hsecNe
                          (by rw [List.length_append, hdh3_len]; rcases e.hsecCap with hc | hc <;> omega)
                          (hctErr hdh3f hopk)
                          (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                          (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)
                          (hb41 hdh3f hopk)))
                | some opk =>
                  dsimp only [OptKeyPairAt, KeyPairAt]; ir_steps
                  ir_branch hopk_eq
                  · exact IRReachesExit.conseq (by dsimp only [B31PreState]; sep_frame)
                      (IRReachesExit.exit_hook (Or.inl (hb31_ok opk hopk hdh3f)))
                  · exfalso; revert hopk_eq; decide
            · exact ⟨by rw [hdh3_len]; rfl,
                by rcases e.hsecCap with hc | hc <;> rw [hc] at hprevLen hsecBnd <;>
                     rw [hprevLen] <;> bv_omega,
                by simpa using hdh3Bnd⟩
      · exfalso; revert hne3; decide
  · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa3_32, hsa3_32⟩

/-- Shared `B9..B30` (`DH2`, `DH3`, `ourOpkKp` dispatch) over `pqxdhNo31IR`,
uniform in `e.secCap ∈ {192, 160}` with `secInit.length = e.secCap - 128`
(reused directly by `Bug02Accept` and `Bug03And31Accept`). -/
theorem pqxdh_mut_b9_to_b31
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {secInit pad6 : List (BitVec 8)} {pa2 sa2 : Nat}
    (hpar304 : e.paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hinitLen : secInit.length = e.secCap - 128)
    (hpa2_lb : e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 ≤ pa2)
    (hsa2_lb : e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 ≤ sa2)
    (heval_dh2 : (e.dh2 == List.replicate 32 0#8) = true →
      acceptRes = .error .invalidKeyAgreement)
    (heval_dh3 : (e.dh2 == List.replicate 32 0#8) = false →
      (e.dh3 == List.replicate 32 0#8) = true →
      acceptRes = .error .invalidKeyAgreement)
    (hctErr : (e.dh2 == List.replicate 32 0#8) = false →
      (e.dh3 == List.replicate 32 0#8) = false → e.ourOpkKp = none → e.ctErrOk)
    (b31Hook : Nat → List Val → SepProp → Prop)
    (hb31_ok : ∀ opk, e.ourOpkKp = some opk →
      (e.dh2 == List.replicate 32 0#8) = false → (e.dh3 == List.replicate 32 0#8) = false →
      b31Hook 31 [.i64 e.paramsPtr, .i64 e.sretPtr]
        (B31PreState e opk secBuf ((secInit ++ e.dh2) ++ e.dh3) pad6
          (pa2 - mallocPhysCost 32 - mallocPhysCost 32)
          (sa2 - mallocSlotsCost 32 - mallocSlotsCost 32)))
    (hb41 : (e.dh2 == List.replicate 32 0#8) = false →
      (e.dh3 == List.replicate 32 0#8) = false → e.ourOpkKp = none →
      ∀ (ctPtr : BitVec 64) (ctRest : List (BitVec 8)),
        e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
        e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
        ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
        PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
          (e.b41State secBuf ctPtr ((secInit ++ e.dh2) ++ e.dh3) ctRest
            (pa2 - mallocPhysCost 32 - mallocPhysCost 32)
            (sa2 - mallocSlotsCost 32 - mallocSlotsCost 32))) :
    IRReachesExit pqxdhNo31IR (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost (fun b a P => b31Hook b a P ∨ exitHook b a P)
      9 [.i64 e.paramsPtr, .i64 (BitVec.ofNat 64 secInit.length),
         .i64 e.sretPtr, .i64 secBuf]
      (ctx ∗ ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secInit.length) ∗
        ptsToUninit (e.ab 0 + 24#64) 24 ∗ ptsToUninit (e.ab 0 + 48#64) 4808 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full secInit ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secInit.length) 128 ∗
        m.Block secBuf e.secCap ∗ e.unpackedParams pad6 ∗ e.ctBoxOwn ∗
        m.Heap pa2 sa2) := by
  let liftTail : ∀ {bid args P}, isTailBlock bid = true → PqxdhMutReaches e bid args P →
      IRReachesExit pqxdhNo31IR (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost (fun b a P => b31Hook b a P ∨ exitHook b a P) bid args P :=
    fun ht h => IRReachesExit.mono_exitHook (fun _ _ _ hx => Or.inr hx)
      (tail_transfer_to_no31 ht h)
  have hdh2_len : e.dh2.length = 32 := (x25519Ref _ _).toList_length
  have hpa2_32 : mallocPhysCost 32 ≤ pa2 := by
    have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
  have hsa2_32 : mallocSlotsCost 32 ≤ sa2 := by
    have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
  dsimp only [PqxdhMutEnv.unpackedParams]
  ir_enter
  ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
    (e.ab 0 + 24#64) (e.paramsPtr + 0x20#64) (e.paramsPtr + 0xa0#64)
    e.dqP e.dqP e.ourIdSk e.theirEk pa2 sa2))
  · by_cases hdh2z : (e.dh2 == List.replicate 32 0#8) = true
    · ir_sep_apply (open_curve_agree_err hdh2z)
      ir_exists pad15; ir_pure_left hpad15; ir_steps
      ir_branch heq2
      · ir_sep_apply (pqxdh_forget_dh_err_slots (e.ab 0) (BitVec.ofNat 64 secInit.length) pad15)
        ir_sep_apply (forget_ptsTo secBuf secInit secInit.length rfl)
        ir_sep_apply (uninit_merge secBuf secInit.length 128
          (by rcases e.hsecCap with hc | hc <;> omega))
        rw [show secInit.length + 128 = e.secCap by rcases e.hsecCap with hc | hc <;> omega]
        ir_sep_apply (e.repack_unpacked hpar304 hpad6)
        exact IRReachesExit.conseq (by sep_frame)
          (liftTail (by decide) (pqxdh_mut_b15_dh_err e (by simp [hpad15]) hsecNe
            (heval_dh2 hdh2z)
            (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
            (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)))
      · exfalso; revert heq2; decide
    · have hdh2f : (e.dh2 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh2z
      ir_sep_apply (open_curve_agree_ok hdh2f)
      ir_exists dh2Buf; ir_pure_left ⟨hdh2Ne, hdh2Bnd⟩; ir_steps
      ir_branch heq2
      · exfalso; revert heq2; decide
      · ir_enter; ir_steps
        ir_branch hhi2
        · exfalso
          rcases e.hsecCap with hc | hc <;> rw [hc] at hinitLen hhi2 <;>
            rw [hinitLen] at hhi2 <;> revert hhi2 <;> decide
        · ir_enter
          ir_branch hdh2z'
          · exfalso; simp at hdh2z'
          · ir_enter
            ir_sep_apply (uninit_split (secBuf + BitVec.ofNat 64 secInit.length) 32 96 (by decide))
            have hadd32 : (secBuf + BitVec.ofNat 64 secInit.length) + (32 : BitVec 64) =
                secBuf + BitVec.ofNat 64 (secInit ++ e.dh2).length := by
              rw [List.length_append, hdh2_len]
              rcases e.hsecCap with hc | hc <;> rw [hc] at hinitLen <;>
                rw [hinitLen] <;> bv_omega
            rw [hadd32]
            ir_call (memcpyUninitSpec .full e.dh2)
            · ir_pure_left _; ir_steps
              ir_sep_apply (forget_ptsTo dh2Buf e.dh2 32 hdh2_len)
              set pa3 := pa2 - mallocPhysCost 32
              set sa3 := sa2 - mallocSlotsCost 32
              ir_call (freeBlockNoRefundSpec m.Heap m.Block dh2Buf 32 pa3 sa3 m.freeStackNeed)
              · ir_steps
                ir_sep_apply (merge_sec_32 secBuf secInit e.dh2
                  (by rcases e.hsecCap with hc | hc <;> omega) hdh2_len)
                ir_sep_apply (pqxdh_forget_dh_slot (e.ab 0) dh2Buf)
                have hlen_bv : BitVec.ofNat 64 secInit.length + (32 : BitVec 64) =
                    BitVec.ofNat 64 (secInit ++ e.dh2).length := by
                  rw [List.length_append, hdh2_len]
                  rcases e.hsecCap with hc | hc <;> rw [hc] at hinitLen <;>
                    rw [hinitLen] <;> rfl
                rw [hlen_bv]
                exact IRReachesExit.conseq (by dsimp only [PqxdhMutEnv.unpackedParams]; sep_frame)
                  (pqxdh_mut_b14_to_b31 e hpar304 hpad6 hsecNe hsecBnd
                    (by rw [List.length_append, hdh2_len]; rcases e.hsecCap with hc | hc <;> omega)
                    (by omega) (by omega)
                    (heval_dh3 hdh2f) (hctErr hdh2f) b31Hook
                    (fun opk hopk hdh3f => hb31_ok opk hopk hdh2f hdh3f)
                    (hb41 hdh2f))
            · exact ⟨by rw [hdh2_len]; rfl,
                by rcases e.hsecCap with hc | hc <;> rw [hc] at hinitLen hsecBnd <;>
                     rw [hinitLen] <;> bv_omega,
                by simpa using hdh2Bnd⟩
  · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa2_32, hsa2_32⟩

end TailBlocks

end BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
