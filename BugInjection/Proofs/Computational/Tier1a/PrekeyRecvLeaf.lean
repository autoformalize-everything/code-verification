/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# Turnkey Image-Free Fresh-Bob PreKey Leaf Helpers

Image-free (`0` `GeneratedLean.BugInjectionMutant*`, `0` `Symbolic.*`) wrappers
over `PrekeyRecvDom` + `RecvMutPure` for `Bug03`, `SmallSubgroup`, `Bug31`,
`Bug02`, and `Bug19`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf

open Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.RustStd
open CryptoGames.HMAC CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoGames.MLKEM
open CryptoVerification.E2E CryptoVerification.SignalSession
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm
open LibsignalBinary.Proofs.LinkBase LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Wire.Spec LibsignalBinary.Proofs.Protocol.Placement
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
open LibsignalBinary.Proofs.Protocol.Pqxdh1a LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i LibsignalBinary.Proofs.Protocol.AllocGrow
open LibsignalBinary.Proofs.Protocol.CoreCurve LibsignalBinary.Proofs.Protocol.CryptoHkdf1
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
open LibsignalBinary.Proofs.Cli.Spec LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.LinkBudgets LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend LibsignalBinary.Proofs.Cli.LinkExtProtocol
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 LibsignalBinary.Proofs.Cli.MainDeps
open LibsignalBinary.Proofs.Cli.MainExecStartup LibsignalBinary.Proofs.Cli.MainExecStartup2
open LibsignalBinary.Proofs.Cli.MainRunDefs LibsignalBinary.Proofs.Cli.MainBridge3
open LibsignalBinary.Proofs.Cli.MainBridge8
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
open BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
open BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp
open BugInjection.Proofs.Computational.Tier1a.Bug02Accept
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure
open BugInjection.Proofs.Computational.Tier1a.Witnesses

/-! ## 1. `CliExtProtocol` Constructors for Mutated `Pqxdh::accept` Bugs -/

/-- `bobPre` predicate for `SmallSubgroup` (independent of `kSec` contents). -/
def smallSubgroupBobPre (_oIk : IdentityKey) (oSk : PrivateKey)
    (oSpk : KeyPair) (tIk : IdentityKey) (tEk : PublicKey)
    (ct : List (BitVec 8)) (oOpk : Option KeyPair) : Prop :=
  ∀ kSec, kSec.length = 3168 → SmallSubgroupHappyDom oSk oSpk tIk tEk kSec ct oOpk

/-- `bobPre` predicate for `Natural/Bug02` (independent of `kSec` contents). -/
def bug02BobPre (_oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair)
    (tIk : IdentityKey) (tEk : PublicKey) (ct : List (BitVec 8))
    (oOpk : Option KeyPair) : Prop :=
  ∀ kSec, kSec.length = 3168 → Bug02HappyDom oSk oSpk tIk tEk kSec ct oOpk

/-- `CliProtocolModelOps` for `Bug03` (`k = .bug03`) and `Bug31` (`k = .bug31`). -/
noncomputable def recvPatchOps (k : PatchKind) : CliProtocolModelOps :=
  recvPqxdhMutOps (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik)
    (fun _ _ _ _ _ _ _ => True)
    (pqxdhPatchAcceptEval k.checkIk k.dh4Ik realCrypto.F kyber1024Decaps)

/-- `CliProtocolModelOps` for `Historical/SmallSubgroup`. -/
noncomputable def recvSmallSubgroupOps : CliProtocolModelOps :=
  recvPqxdhMutOps (fun _ _ _ _ _ _ _ => true) smallSubgroupBobPre
    (smallSubgroupAcceptEval realCrypto.F kyber1024Decaps)

/-- `CliProtocolModelOps` for `Natural/Bug02`. -/
noncomputable def recvBug02Ops : CliProtocolModelOps :=
  recvPqxdhMutOps (fun _ _ _ _ _ _ _ => true) bug02BobPre
    (bug02AcceptEval realCrypto.F kyber1024Decaps)

private structure PqxdhAcceptDeps (e : RecvEnv) where
  decaps_len : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyber1024Decaps dk ct).length = 32
  alloc : ∀ pa sa, AbiCallOk e.onExit (e.pl.symAddr rustAllocSym) e.mainCtx
    (rdlAllocSpec e.m.Heap e.m.Block pa sa e.m.mallocStackNeed)
  dealloc : ∀ ptr sz pa sa,
    AbiCallOk e.onExit (e.pl.symAddr rustDeallocSym) e.mainCtx
      (LibsignalBinary.Proofs.Protocol.DropGlue.freeBlockNoRefundSpec
        e.m.Heap e.m.Block ptr sz pa sa e.m.freeStackNeed)
  no_alloc : AbiCallOk e.onExit (e.pl.symAddr rustNoAllocShimSym) e.mainCtx rustNoAllocShimSpec
  dh_agree : ∀ sr skP pkP dqSk dqPk sk pk pa sa,
    AbiCallOk e.onExit (e.pl.symAddr privateKeyCalculateAgreementSym) e.mainCtx
      (LibsignalBinary.Proofs.Protocol.CoreCurve.privateKeyCalculateAgreementSpec
        e.m sr skP pkP dqSk dqPk sk pk pa sa)
  kyber_decaps : ∀ dkPtr ctPtr sretPtr dqDk dqCt dk ct,
    AbiCallOk e.onExit (e.pl.symAddr kyber1024DecapsulateSym) e.mainCtx
      (kyberDecapsTermCallSpec kyber1024Decaps 65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct)
  mc : ∀ dq bs, AbiCallOk e.onExit (e.pl.symAddr "memcpy") e.mainCtx (memcpyUninitSpec dq bs)
  hkdf_expand : ∀ hp icp ip op dqH dqC dqI prk info okmLen pa sa,
    AbiCallOk e.onExit (e.pl.atomAddr hkdfExpandMultiInfoAtom.id) e.mainCtx
      (hkdfExpandMultiInfoSpec realCrypto.F (e.m.Heap pa sa) hp icp ip op dqH dqC dqI
        prk info okmLen)
  hkdf_extract : ∀ op sp ip dqS dqI salt? ikm pa sa,
    AbiCallOk e.onExit (e.pl.atomAddr hkdfExtractAtom.id) e.mainCtx
      (hkdfExtractSpec realCrypto.F (e.m.Heap pa sa) op sp ip dqS dqI salt? ikm)

private theorem mkPqxdhAcceptDeps (e : RecvEnv) (c : RecvBaseCtxs e) : PqxdhAcceptDeps e :=
  let hnp := e.toLoaded c.hload
  let hcrypto := cliProtocolExtCrypto_of_nonProtocol e.hfull e.inp e.Q e.sp0 e.γ hnp e.toMCtx
  let hsupp := cliRecvProtocolExtSupp (onExit := e.onExit) e.hfull c.hwire hnp
  let hrt_ctx := nonProtocol_to_runtime hnp
  let hsha := cli_sha256_compress_of_nonProtocol e.hfull e.inp e.Q e.sp0 e.γ hnp e.toMCtx
  let hmc := cli_memcpy_uninit_of_nonProtocol (onExit := e.onExit) e.hfull hnp
  let hms_ := cli_memset_uninit_of_nonProtocol (onExit := e.onExit) e.hfull hnp
  { decaps_len := hcrypto.decaps_len
    alloc := fun pa' sa' => c.hrt.rust_alloc_ok e.m pa' sa' hrt_ctx e.toMCtx
    dealloc := fun ptr sz pa' sa' =>
      LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
        e.m ptr sz pa' sa' e.hfull.protocolFull.core hrt_ctx e.toMCtx
    no_alloc := c.hrt.rust_no_alloc_shim_ok (onExit := e.onExit) hrt_ctx
    dh_agree := fun sr skP pkP dqSk dqPk sk pk pa' sa' =>
      private_key_calculate_agreement_sym_ok e.m sr skP pkP dqSk dqPk sk pk pa' sa'
        e.hfull.protocolFull.core c.hrt hcrypto (e.toLoaded c.hprot.core)
        (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
        hrt_ctx e.toMCtx hsupp.subtle_black_box_dalek_ok
    kyber_decaps := hsupp.kyber_decaps_term_ok
    mc := hmc
    hkdf_expand := fun hp icp ip op dqH dqC dqI prk info okmLen pa' sa' =>
      hkdf_expand_multi_info_atom_ok realCrypto.F (e.m.Heap pa' sa') hp icp ip op dqH dqC dqI
        prk info okmLen (e.toLoaded c.hprot.crypto) e.hfull.protocolFull.core.no_veneers
        (hsha pa' sa') hmc hms_
    hkdf_extract := fun op sp ip dqS dqI salt? ikm pa' sa' =>
      hkdf_extract_atom_ok realCrypto.F (e.m.Heap pa' sa') op sp ip dqS dqI salt? ikm
        (e.toLoaded c.hprot.crypto) e.hfull.protocolFull.core.no_veneers
        (hsha pa' sa') hmc hms_ }

private theorem pqxdhAccept_isCanon_ok (e : RecvEnv) (c : RecvBaseCtxs e)
    (hcanonCtx : e.LoadedCtx ⊢ ProtocolPqxdhCanonCtx e.pl)
    (htfCtx : e.LoadedCtx ⊢ EdwardsTorsionFreeCtx e.pl)
    (hplCanon : ProtocolPqxdhCanonPlacement e.pl)
    (hplTf : EdwardsTorsionFreePlacement e.pl)
    (pkP : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    AbiCallOk e.onExit (e.pl.symAddr publicKeyIsCanonicalSym) e.mainCtx
      (publicKeyIsCanonicalSpec pkP dq pk) :=
  let hcrypto := cliProtocolExtCrypto_of_nonProtocol e.hfull e.inp e.Q e.sp0 e.γ
    (e.toLoaded c.hload) e.toMCtx
  LibsignalBinary.Proofs.Protocol.CoreVerify1.public_key_is_canonical_sym_ok
    (Rep := LibsignalBinary.Proofs.Crypto.Curve25519.Top.Ed51Rep) pkP dq pk
    e.hfull.protocolFull.core hplCanon (e.toLoaded hcanonCtx) hcrypto.mont_to_ed_ok
    (fun ptPtr dqPt pt Pt =>
      hcrypto.ed_torsion_free_ok ptPtr dqPt pt Pt hplTf (e.toLoaded htfCtx))

private theorem pqxdhAccept_vecAppend_ok (e : RecvEnv) (c : RecvBaseCtxs e)
    (hcanonCtx : e.LoadedCtx ⊢ ProtocolPqxdhCanonCtx e.pl)
    (selfP otherP : BitVec 64) (dq : Dfrac) (cap : Nat)
    (bs other : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk e.onExit (e.pl.atomAddr vecAppendElementsAtom.id) e.mainCtx
      (LibsignalBinary.Proofs.Protocol.AllocGrow.vecAppendElementsSpec
        e.m.Heap e.m.Block selfP otherP dq cap bs other pa sa
        (112 + e.m.mallocStackNeed.max (Nat.max 64 e.m.reallocStackNeed))) :=
  vec_append_elements_atom_ok _ selfP otherP dq cap bs other pa sa e.hfull.protocolFull.core
    (e.toLoaded c.hprot.allocDrop) (e.toLoaded hcanonCtx)
    (nonProtocol_to_runtime (e.toLoaded c.hload)) e.toMCtx

/-- Turnkey zero-excuse `CliExtProtocol` for `Natural/Bug03` and `Natural/Bug31`. -/
theorem cliExtProtocol_recv_pqxdhPatch (k : PatchKind) {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hsym_acc : pl.symAddr pqxdhAcceptSym = pl.atomAddr k.atom.id)
    (hcode_acc : LoadedCtx ⊢ CodeAtomLoaded k.atom pl)
    (hnoVen_acc : ∀ off, pl.veneerAt k.atom.id off = none)
    (hro400 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.cst16_off4d0Atom pl)
    (hro362 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      (recvPatchOps k) abortPre :=
  let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, sp0, phnum, phdrBytes, tdataBytes,
    LoadedCtx, i, P, γ, lseFlag, featWord, hfull, inferInstance⟩
  let c : RecvBaseCtxs e :=
    ⟨hplFmt, hrt, hwire, hload, hprot, hset_ctx, hfind_ctx, hcodecs, hderive_ctx, hmkg_ctx, hfmt_load⟩
  cliExtProtocol_recv_pqxdhMut e c (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik)
    (fun _ _ _ _ _ _ _ => True) (pqxdhPatchAcceptEval k.checkIk k.dh4Ik realCrypto.F kyber1024Decaps)
    htls hbob_ctx hrc_ctx hcmk_ctx hroLoc
    fun sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa _ _ => by
      let d := mkPqxdhAcceptDeps e c
      rw [hsym_acc]
      exact pqxdh_patch_accept_ok k realCrypto.F kyber1024Decaps _
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (e.toLoaded hcode_acc) hnoVen_acc (e.toLoaded hro400) (e.toLoaded hro4d0)
        (e.toLoaded hro362) d.decaps_len d.alloc d.dealloc d.no_alloc
        (pqxdhAccept_isCanon_ok e c hcanonCtx htfCtx hplCanon hplTf)
        d.dh_agree d.kyber_decaps d.mc d.hkdf_expand d.hkdf_extract
        (pqxdhAccept_vecAppend_ok e c hcanonCtx)

/-- Turnkey zero-excuse `CliExtProtocol` for `Historical/SmallSubgroup`. -/
theorem cliExtProtocol_recv_smallSubgroup {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hsym_acc : pl.symAddr pqxdhAcceptSym = pl.atomAddr smallSubgroupAcceptAtom.id)
    (hcode_acc : LoadedCtx ⊢ CodeAtomLoaded smallSubgroupAcceptAtom pl)
    (hnoVen_acc : ∀ off, pl.veneerAt smallSubgroupAcceptAtom.id off = none)
    (hro362 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      recvSmallSubgroupOps abortPre :=
  let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, sp0, phnum, phdrBytes, tdataBytes,
    LoadedCtx, i, P, γ, lseFlag, featWord, hfull, inferInstance⟩
  let c : RecvBaseCtxs e :=
    ⟨hplFmt, hrt, hwire, hload, hprot, hset_ctx, hfind_ctx, hcodecs, hderive_ctx, hmkg_ctx, hfmt_load⟩
  cliExtProtocol_recv_pqxdhMut e c (fun _ _ _ _ _ _ _ => true) smallSubgroupBobPre
    (smallSubgroupAcceptEval realCrypto.F kyber1024Decaps) htls hbob_ctx hrc_ctx hcmk_ctx hroLoc
    fun sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa hbp hk3168 => by
      let d := mkPqxdhAcceptDeps e c
      rw [hsym_acc]
      exact small_subgroup_accept_ok _ realCrypto.F kyber1024Decaps d.decaps_len
        (e.toLoaded hcode_acc) hnoVen_acc (e.toLoaded hro362) d.alloc d.dealloc d.no_alloc
        d.dh_agree d.kyber_decaps d.mc d.hkdf_expand d.hkdf_extract
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa (hbp kSec hk3168)

/-- Turnkey zero-excuse `CliExtProtocol` for `Natural/Bug02`. -/
theorem cliExtProtocol_recv_bug02 {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hsym_acc : pl.symAddr pqxdhAcceptSym = pl.atomAddr bug02AcceptAtom.id)
    (hcode_acc : LoadedCtx ⊢ CodeAtomLoaded bug02AcceptAtom pl)
    (hnoVen_acc : ∀ off, pl.veneerAt bug02AcceptAtom.id off = none)
    (hro400 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.cst16_off4d0Atom pl)
    (hro362 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      recvBug02Ops abortPre :=
  let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, sp0, phnum, phdrBytes, tdataBytes,
    LoadedCtx, i, P, γ, lseFlag, featWord, hfull, inferInstance⟩
  let c : RecvBaseCtxs e :=
    ⟨hplFmt, hrt, hwire, hload, hprot, hset_ctx, hfind_ctx, hcodecs, hderive_ctx, hmkg_ctx, hfmt_load⟩
  cliExtProtocol_recv_pqxdhMut e c (fun _ _ _ _ _ _ _ => true) bug02BobPre
    (bug02AcceptEval realCrypto.F kyber1024Decaps) htls hbob_ctx hrc_ctx hcmk_ctx hroLoc
    fun sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa hbp hk3168 => by
      let d := mkPqxdhAcceptDeps e c
      rw [hsym_acc]
      exact bug02_accept_ok _ realCrypto.F kyber1024Decaps d.decaps_len
        (e.toLoaded hcode_acc) hnoVen_acc (e.toLoaded hro400) (e.toLoaded hro4d0)
        (e.toLoaded hro362) d.alloc d.dealloc d.no_alloc
        (pqxdhAccept_isCanon_ok e c hcanonCtx htfCtx hplCanon hplTf)
        d.dh_agree d.kyber_decaps d.mc d.hkdf_expand d.hkdf_extract
        (pqxdhAccept_vecAppend_ok e c hcanonCtx)
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa (hbp kSec hk3168)

/-! ## 2. Turnkey Pure + Domain PreKey Evaluation Bridges -/

private theorem freshBob_reject_bridge {pops : CliProtocolModelOps} {st : PqParty}
    {m : PreKeyMessageFields} {pm : PreKeySignalMessage}
    {accFast acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    {ccFast : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey)}
    (hst : FreshBobSt st) (hparse : pksmParse m.bytes = some pm)
    (hmeta : pkToE? pm = some m ∧ pm.message.messageVersion = 4#8 ∧
      (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hm_id : m.idPub = Witnesses.aliceIdPub) (hm_reg : m.regId = 1111#32)
    (hm_spk : m.spkId = 7#32) (hm_kpk : m.kpkId = 9#32)
    (hopk_st : ∀ j, m.opkId = some j → List.lookup j st.oneTime = some (some opk3Priv))
    (hacc_eq : accFast = acc)
    (hlen : ∀ oSk oSpk tIk tEk kSec ctBs oOpk rk ck pqr,
      acc oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr) →
      rk.length = 32 ∧ pqr.length = 32)
    (hbob_eval : pops.bobEval = pqxdhBobEvalOf acc cliSpqrInitB2A)
    (hcc : ccFast = pops.createChainEval)
    (hcmk : pops.consumeMkEval = RatchetState.consumeMessageKey)
    (hops_ok : FreshBobOpsOk pops)
    (hspqr : pops.spqrRecvTerminates = SpqrRecvNoDecaps.SpqrRecvNoHdrDom)
    (hcmkDom : ∀ a b c d e, pops.consumeMkDom a b c d e)
    (hbp : pops.bobPre bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
      (8#8 :: m.kyberCt.toList) (m.opkId.map fun _ => bobOpkKp0))
    (hbool : (match evalBobFast accFast ⟨m.baseKey⟩ (8#8 :: m.kyberCt.toList)
        (m.opkId.map fun _ => bobOpkKp0) with
      | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState pm.message.pqRatchet
      | .error _ => false) = true)
    (herr : hrmIsErr (match evalBobFast accFast ⟨m.baseKey⟩ (8#8 :: m.kyberCt.toList)
        (m.opkId.map fun _ => bobOpkKp0) with
      | .ok bobSd => evalTryDecryptHsFast ccFast RatchetState.consumeMessageKey bobSd
          pm.message .preKey FastPEParams.partyAddrsAB false (keyToBytes32 recvCoins0)
      | .error _ => .panic) = true) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: m.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (hrmStackMax pops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: m.bytes) ∧
    cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (keyToBytes32 recvCoins0) (wirePrekey :: m.bytes) = .exited 1 [] (filesOf inp.files) := by
  obtain ⟨bobSd0, bobSd, hbob_sd0, hmk, hbob_parts, hlik, hrik, _, _, _, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool hacc_eq hlen ⟨m.baseKey⟩ (8#8 :: m.kyberCt.toList)
      (m.opkId.map fun _ => bobOpkKp0) pm.message.pqRatchet hbool
  rw [hbob_fast] at herr
  have htry_eq := tryDecryptHs_err_of_fast hops_ok hcc hcmk hlik hrik herr
  have hbob_eq : (pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
      Witnesses.kpk9.pub.toList Witnesses.kpk9.sec.toList (8#8 :: m.kyberCt.toList)
      (m.opkId.map fun _ => bobOpkKp0) false bobSpkKp0).map mkBobSd = .ok bobSd := by
    rw [hbob_eval, hbob_sd0]; simp only [Except.map, hmk]
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge hst recvCoins0 hmeta.2.2 hparse hmeta.1
    hm_id hm_reg hm_spk hm_kpk hmeta.2.1 hopk_st hops_ok hbp hbob_eq hbob_parts
    (spqrRecvNoHdrDom_of_pops pops hops_ok.trEx hspqr hspqr_b)
    (fun _ _ _ _ _ _ => hcmkDom _ _ _ _ _) (fun _ _ _ _ _ _ _ _ => hcmkDom _ _ _ _ _)
    (fun _ _ h => by rw [htry_eq] at h; cases h)
  rw [htry_eq] at heval; exact ⟨hpre, heval⟩

private theorem freshBob_accept_bridge {pops : CliProtocolModelOps}
    {m : PreKeyMessageFields} {pm : PreKeySignalMessage}
    {accFast acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (hparse : pksmParse m.bytes = some pm)
    (hmeta : pkToE? pm = some m ∧ pm.message.messageVersion = 4#8 ∧
      (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hm_id : m.idPub = Witnesses.aliceIdPub) (hm_reg : m.regId = 1111#32)
    (hm_spk : m.spkId = 7#32) (hm_kpk : m.kpkId = 9#32) (hm_opk : m.opkId = none)
    (hacc_eq : accFast = acc)
    (hlen : ∀ oSk oSpk tIk tEk kSec ctBs oOpk rk ck pqr,
      acc oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr) →
      rk.length = 32 ∧ pqr.length = 32)
    (hbob_eval : pops.bobEval = pqxdhBobEvalOf acc cliSpqrInitB2A)
    (hcc : createChainEvalFast = pops.createChainEval)
    (hcmk : pops.consumeMkEval = RatchetState.consumeMessageKey)
    (hops_ok : FreshBobOpsOk pops)
    (hspqr : pops.spqrRecvTerminates = SpqrRecvNoDecaps.SpqrRecvNoHdrDom)
    (hcmkDom : ∀ a b c d e, pops.consumeMkDom a b c d e)
    (hbp : pops.bobPre bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
      (8#8 :: m.kyberCt.toList) none)
    (hbool : (match evalBobFast accFast ⟨m.baseKey⟩ (8#8 :: m.kyberCt.toList) none with
      | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState pm.message.pqRatchet
      | .error _ => false) = true)
    (hok : hrmIsOk (match evalBobFast accFast ⟨m.baseKey⟩ (8#8 :: m.kyberCt.toList) none with
      | .ok bobSd => evalTryDecryptHsFast createChainEvalFast RatchetState.consumeMessageKey
          bobSd pm.message .preKey FastPEParams.partyAddrsAB false (keyToBytes32 recvCoins0)
      | .error _ => .panic) = true) :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: m.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (hrmStackMax pops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: m.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins0) (wirePrekey :: m.bytes) = .exited 0 out fs := by
  obtain ⟨bobSd0, bobSd, hbob_sd0, hmk, hbob_parts, hlik, hrik, _, _, _, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool hacc_eq hlen ⟨m.baseKey⟩ (8#8 :: m.kyberCt.toList) none
      pm.message.pqRatchet hbool
  rw [hbob_fast] at hok
  obtain ⟨pt, sd'', htry_eq⟩ := tryDecryptHs_ok_of_fast hops_ok hcc hcmk hlik hrik hok
  have hbob_eq : (pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
      Witnesses.kpk9.pub.toList Witnesses.kpk9.sec.toList (8#8 :: m.kyberCt.toList)
      (m.opkId.map fun _ => bobOpkKp0) false bobSpkKp0).map mkBobSd = .ok bobSd := by
    rw [hbob_eval, hm_opk, Option.map_none, hbob_sd0]; simp only [Except.map, hmk]
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge (st := bobSt0)
    { hdom := bobSt0_inSpecDomain } recvCoins0 hmeta.2.2 hparse hmeta.1 hm_id hm_reg hm_spk
    hm_kpk hmeta.2.1 (fun _ h => by rw [hm_opk] at h; cases h) hops_ok
    (by rw [hm_opk]; exact hbp) hbob_eq hbob_parts
    (spqrRecvNoHdrDom_of_pops pops hops_ok.trEx hspqr hspqr_b)
    (fun _ _ _ _ _ _ => hcmkDom _ _ _ _ _) (fun _ _ _ _ _ _ _ _ => hcmkDom _ _ _ _ _)
    (fun pt' sd' h =>
      sessionDataBounded_of_parts
        (sessionDataParts_hsTryDecrypt (pops := pops) hbob_parts.1
          (let hi := trExtract_inv_of_bobParts hops_ok.trEx hbob_parts.2.1 hbob_parts.2.2.2
           fun s tr htr => ⟨(hi s tr htr).1, (hi s tr htr).2.1⟩)
          (fun tr' => applyTrProto_trSessionAfter_of hops_ok.trAfter tr' bobSd)
          hcmk h hops_ok.evict hops_ok.commit))
  rw [htry_eq] at heval; obtain ⟨_, _, hres⟩ := heval; exact ⟨hpre, pt, _, hres.1⟩

/-- `Natural/Bug19`: `cliExecPre` + mutant rejects `cleanMsg0` (`exit 1`). -/
theorem bug19_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: cleanMsg0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvBug19Ops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K recvBug19Ops recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K recvBug19Ops recvMutStoresSpqrOps)
      (hrmStackMax recvBug19Ops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsg0.bytes) ∧
    cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsg0.bytes) = .exited 1 [] (filesOf inp.files) :=
  freshBob_reject_bridge (pops := recvBug19Ops) (st := bobSt0)
    (accFast := pqxdhAcceptEvalFast) (ccFast := bug19CreateChainEvalFast)
    { hdom := bobSt0_inSpecDomain } cleanPksm0_eq cleanPksm0_meta rfl rfl rfl rfl
    (fun _ h => by cases h) pqxdhAcceptEvalFast_eq
    (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhAcceptEval_lengths h) rfl bug19CreateChainEvalFast_eq
    rfl {} rfl (fun _ _ _ _ _ => trivial) trivial cleanMsg0_spqrRecvNoHdrDom_bool bug19TryFast_isErr

/-- `Natural/Bug03`: `cliExecPre` + mutant accepts `highBitMsg0` (`exit 0`). -/
theorem bug03_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: highBitMsg0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps (recvPatchOps .bug03) recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K (recvPatchOps .bug03) recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K (recvPatchOps .bug03) recvMutStoresSpqrOps)
      (hrmStackMax (recvPatchOps .bug03) recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: highBitMsg0.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins0) (wirePrekey :: highBitMsg0.bytes) = .exited 0 out fs :=
  freshBob_accept_bridge (pops := recvPatchOps .bug03)
    (accFast := pqxdhPatchAcceptEvalFast true false)
    highBitPksm_eq highBitPksm_meta rfl rfl rfl rfl rfl (pqxdhPatchAcceptEvalFast_eq true false)
    (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhPatchAcceptEval_lengths h) rfl createChainEvalFast_eq
    rfl {} rfl (fun _ _ _ _ _ => trivial) trivial bug03_spqrRecvNoHdrDom_bool bug03TryFast_isOk

/-- `Historical/SmallSubgroup`: `cliExecPre` + mutant accepts `highBitMsg0` (`exit 0`). -/
theorem smallSubgroup_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: highBitMsg0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvSmallSubgroupOps recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K recvSmallSubgroupOps recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K recvSmallSubgroupOps recvMutStoresSpqrOps)
      (hrmStackMax recvSmallSubgroupOps recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: highBitMsg0.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins0) (wirePrekey :: highBitMsg0.bytes) = .exited 0 out fs :=
  freshBob_accept_bridge (pops := recvSmallSubgroupOps) (accFast := smallSubgroupAcceptEvalFast)
    highBitPksm_eq highBitPksm_meta rfl rfl rfl rfl rfl smallSubgroupAcceptEvalFast_eq
    (fun _ _ _ _ _ _ _ _ _ _ h => smallSubgroupAcceptEval_lengths h) rfl createChainEvalFast_eq
    rfl {} rfl (fun _ _ _ _ _ => trivial)
    (fun _ hk => let ⟨h1, h2, h3, h4, _, h6⟩ := smallSubgroup_highBit_happyDom; ⟨h1, h2, h3, h4, hk, h6⟩)
    smallSubgroup_spqrRecvNoHdrDom_bool smallSubgroupTryFast_isOk

/-- `Natural/Bug31`: `cliExecPre` + mutant rejects `cleanMsgOpk0` (`exit 1`). -/
theorem bug31_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0Opk (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps (recvPatchOps .bug31) recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K (recvPatchOps .bug31) recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K (recvPatchOps .bug31) recvMutStoresSpqrOps)
      (hrmStackMax (recvPatchOps .bug31) recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsgOpk0.bytes) ∧
    cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsgOpk0.bytes) = .exited 1 [] (filesOf inp.files) :=
  freshBob_reject_bridge (pops := recvPatchOps .bug31) (st := bobSt0Opk)
    (accFast := pqxdhPatchAcceptEvalFast false true) (ccFast := createChainEvalFast)
    { hdom := bobSt0Opk_inSpecDomain } cleanPksmOpk0_eq cleanPksmOpk0_meta rfl rfl rfl rfl
    (fun _ hj => by injection hj with hj'; subst hj'; rfl) (pqxdhPatchAcceptEvalFast_eq false true)
    (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhPatchAcceptEval_lengths h) rfl createChainEvalFast_eq
    rfl {} rfl (fun _ _ _ _ _ => trivial) trivial bug31_spqrRecvNoHdrDom_bool bug31TryFast_isErr

/-- `Natural/Bug02`: `cliExecPre` + mutant rejects `cleanMsg0` (`exit 1`). -/
theorem bug02_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: cleanMsg0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvBug02Ops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K recvBug02Ops recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K recvBug02Ops recvMutStoresSpqrOps)
      (hrmStackMax recvBug02Ops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsg0.bytes) ∧
    cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsg0.bytes) = .exited 1 [] (filesOf inp.files) :=
  freshBob_reject_bridge (pops := recvBug02Ops) (st := bobSt0)
    (accFast := bug02AcceptEvalFast) (ccFast := createChainEvalFast)
    { hdom := bobSt0_inSpecDomain } cleanPksm0_eq cleanPksm0_meta rfl rfl rfl rfl
    (fun _ h => by cases h) bug02AcceptEvalFast_eq
    (fun _ _ _ _ _ _ _ _ _ _ h => bug02AcceptEval_lengths h) rfl createChainEvalFast_eq
    rfl {} rfl (fun _ _ _ _ _ => trivial)
    (fun _ hk => let ⟨h1, h2, h3, h4, h5, _, h7⟩ := bug02_cleanMsg0_happyDom; ⟨h1, h2, h3, h4, h5, hk, h7⟩)
    bug02_spqrRecvNoHdrDom_bool bug02TryFast_isErr

end BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
