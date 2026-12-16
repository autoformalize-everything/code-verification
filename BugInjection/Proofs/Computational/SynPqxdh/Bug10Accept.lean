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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs
public import BugInjection.Proofs.Computational.SynPqxdh.Bug10AcceptDecomp
import BugInjection.Proofs.Computational.SynPqxdh.PqxdhAcceptKit
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
import GeneratedLean.ProtocolAtoms

/-!
# Straight-Line VDec Proof of `Synthetic/Bug10` `<Pqxdh as Handshake>::accept` (`SynPqxdh.Bug10Accept`)

Verifies `bug10_pqxdh_accept_{atom,sym}_ok` for `synthetic-pqxdh-kem-ss-omitted`'s
mutated `Pqxdh::accept` under `bug10AcceptPre`, proving that the mutated binary
decapsulates Kyber-1024 and discards `ss`, passing only `0xff^32 ‖ dh1 ‖ dh2 ‖ dh3`
to `hkdf::extract`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.Bug10Accept

open Arm64 AtomSep
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memsetUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.HKDF (hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Top (runtime_satisfies)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolPqxdhCanonPlacement
  ProtocolCoreCtx ProtocolCryptoCtx ProtocolMergedRoCtx kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalAtom publicKeyIsCanonicalPure
  publicKeyIsCanonicalSpec kyberDecapsTermCallSpec hkdfExpandMultiInfoAtom
  hkdfExpandMultiInfoSpec ProtocolExtSupplement)
open LibsignalBinary.Proofs.Protocol.CoreCurve (privateKeyCalculateAgreementSym
  privateKeyCalculateAgreementSpec private_key_calculate_agreement_sym_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (HkdfSaltMem hkdfExtractAtom hkdfExtractSpec
  hkdfExtractRawBytes hkdfExtractRawBytes_length hkdf_extract_atom_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptSym publicKeyIsCanonicalSym OptKeyPairAt
  RecipientParamsOwn pqxdhInfoBytes pqxdhDeriveKeys hkdfExpand_96_length pqxdhBobPreDecapsOk)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (PqxdhAcceptResultOwn dealloc_no_refund_ok intro_ro_pqxdhInfo_of_ro)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (uninit_split uninit_merge uninit_merge_off forget_ptsTo forget_u64)
open BugInjection.Proofs.Computational.SynPqxdh.PqxdhAcceptKit
open BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs
open BugInjection.Proofs.Computational.SynPqxdh.Bug10AcceptDecomp
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data abiCallSpec abiCallSpecSret
  irFnOkWith_abiSret1 liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

abbrev bug10PqxdhAcceptAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

abbrev b10ExpId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId

abbrev b10ExtId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId

abbrev b10Ro362Id :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId

/-! ## 1. Callee Environment (`bug10AcceptCallees` & `bug10AcceptCallees_ok`) -/

private def bug10AcceptCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl bug10PqxdhAcceptMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr req pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pkPtr dq pk, s = abiCallSpec 1 1 (publicKeyIsCanonicalSpec pkPtr dq pk),
    fun s => ∃ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      s = abiCallSpecSret 2 0
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa),
    fun s => ∃ skPtr ctPtr outPtr dqSk dqCt sk ct,
      s = abiCallSpecSret 2 0
        (kyberDecapsTermCallSpec kyberDecaps 65536 skPtr ctPtr outPtr dqSk dqCt sk ct),
    fun s => ∃ dq src, s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    fun _ => False,
    fun s => ∃ hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen pa sa,
      s = abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap pa sa)
        hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen),
    fun s => ∃ outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm pa sa,
      s = abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap pa sa)
        outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private theorem bug10AcceptCallees_symAddr_13 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) :
    (bug10AcceptCallees pl F kyberDecaps m).symAddr 13 = pl.atomAddr b10Ro362Id := by
  simp [bug10AcceptCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, bug10PqxdhAcceptMachCFG,
    AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem bug10AcceptCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hnoVen : ∀ off, pl.veneerAt bug10PqxdhAcceptAtom.id off = none)
    (haddr_exp : pl.atomAddr b10ExpId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_ext : pl.atomAddr b10ExtId = pl.atomAddr hkdfExtractAtom.id)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk)) :
    CalleeAbiEnv onExit bug10PqxdhAcceptAtom pl ctx (pqxdhAcceptSubStack m)
      bug10PqxdhAcceptMachCFG.symSigs (bug10AcceptCallees pl F kyberDecaps m)
      bug10PqxdhAcceptMachCFG.sretSyms := by
  have hnv : ∀ {sym},
      ∀ r ∈ bug10PqxdhAcceptAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
        pl.veneerAt bug10PqxdhAcceptAtom.id r.offset = none :=
    fun {_} => bug10PqxdhAccept_noVen pl (fun off _ => hnoVen off)
  have hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) := fun dq srcBs =>
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy)
  apply calleeAbiEnv_ofList; intro i sym hget
  match i with
  | 0 =>
    cases hget; exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) rfl hnv
      fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [rdlAllocSpec, pqxdhAcceptSubStack]; omega,
        rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 =>
    cases hget; exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) rfl hnv
      fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega,
          dealloc_no_refund_ok m ptr req pa sa hpl hrt hm⟩
  | 2 =>
    cases hget; exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) rfl hnv
      fun _ hs => ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, pqxdhAcceptSubStack]; omega,
        rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 =>
    cases hget; exact calleeEntryOk_abi (symId := 3) (symName := publicKeyIsCanonicalSym) rfl hnv
      fun _ ⟨pkPtr, dq, pk, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [publicKeyIsCanonicalSpec, pqxdhAcceptSubStack]; omega,
          hplCanon.sym_22 ▸ hcanon pkPtr dq pk⟩
  | 4 =>
    cases hget; exact calleeEntryOk_abi_sret (symId := 4)
      (symName := privateKeyCalculateAgreementSym) rfl hnv
      fun _ ⟨sretPtr, skPtr, pkPtr, dqSk, dqPk, sk, pk, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega,
          private_key_calculate_agreement_sym_ok m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa
            hpl (runtime_satisfies hpl.runtime) hextCrypto hcore hro hrt hm
            hextSupp.subtle_black_box_dalek_ok⟩
  | 5 =>
    cases hget; exact calleeEntryOk_abi_sret (symId := 5)
      (symName := kyber1024DecapsulateSym) rfl hnv
      fun _ ⟨skPtr, ctPtr, outPtr, dqSk, dqCt, sk, ct, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [kyberDecapsTermCallSpec, pqxdhAcceptSubStack]; omega,
          hextSupp.kyber_decaps_term_ok skPtr ctPtr outPtr dqSk dqCt sk ct⟩
  | 6 =>
    cases hget; exact calleeEntryOk_abi (symId := 6) (symName := "memcpy") rfl hnv
      fun _ ⟨dq, src, hs⟩ => ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, pqxdhAcceptSubStack]; omega,
        hmemcpy dq src⟩
  | 7 | 10 | 11 | 12 | 13 => cases hget; exact calleeEntryOk_data
  | 8 =>
    cases hget; exact calleeEntryOk_abi_atom (symId := 8) (calleeId := b10ExpId) (by decide) hnv
      fun _ ⟨hkdfPtr, infoCellPtr, infoPtr, okmPtr, dqHkdf, dqCell, dqInfo, prk, info, okmLen, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega,
          haddr_exp ▸ hkdf_expand_multi_info_atom_ok F (m.Heap pa sa) hkdfPtr infoCellPtr infoPtr okmPtr
            dqHkdf dqCell dqInfo prk info okmLen hcrypto hpl.no_veneers
            (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset⟩
  | 9 =>
    cases hget; exact calleeEntryOk_abi_atom (symId := 9) (calleeId := b10ExtId) (by decide) hnv
      fun _ ⟨outPtr, saltPtr, ikmPtr, dqSalt, dqIkm, salt?, ikm, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega,
          haddr_ext ▸ hkdf_extract_atom_ok F (m.Heap pa sa) outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm
            hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset⟩
  | n + 14 => simp at hget

/-! ## 2. Stage 3 (`B42 -> B58`) & Stage 2 (`B29 -> B42`): Kyber Decaps, HKDF & `sret` -/

private theorem bug10_stage3_b42_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (ab : Nat → BitVec 64)
    (sretPtr secBuf : BitVec 64) (sec128 bufPad : List (BitVec 8))
    (pa4 sa4 : Nat) (Frame : SepProp) (post tailPost : List Val → SepProp)
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) (hsecNe : secBuf ≠ 0#64)
    (hab_bnd : (ab 0).toNat + 4856 ≤ 2 ^ 64) (hab_mod16 : (ab 0).toNat % 16 = 8)
    (hbufPad : bufPad.length = 63)
    (hpost :
      (PqxdhAcceptResultOwn m.Block sretPtr .full (.ok (pqxdhDeriveKeys F sec128)) ∗
        m.Heap pa4 sa4 ∗ ptsToUninit (ab 0) 4856 ∗ Frame ∗ emp) ⊢ post []) :
    let prk := hkdfExtractRawBytes F none sec128
    let hmacBs := hmacSha256Bytes F prk [] bufPad
    IRReaches bug10PqxdhAcceptIR (bug10AcceptCallees pl F kyberDecaps m) ab post 42
      [.v128 (word128OfBytesLE hmacBs 0), .i64 96#64, .i64 sretPtr, .i64 secBuf]
      (ctx ∗ ptsToU64 (ab 0) .full 192#64 ∗ ptsToU64 (ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (ab 0 + 16#64) .full 128#64 ∗
        ptsToU64 (ab 0 + 24#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.zeroExtend 64 46#32) ∗
        ptsToUninit (ab 0 + 40#64) 16 ∗ PqHmac9 (ab 0 + 56#64) hmacBs ∗
        ptsToUninit (ab 0 + 200#64) 2992 ∗
        ptsToUninit (ab 0 + 3192#64) 16 ∗
        ptsTo (ab 0 + 3208#64) .full (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
        ptsTo (ab 0 + 3224#64) .full (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
        ptsToUninit (ab 0 + 3240#64) 16 ∗ ptsToUninit (ab 0 + 3256#64) 16 ∗
        ptsTo (ab 0 + 3272#64) .full (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
        ptsTo (ab 0 + 3288#64) .full (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
        ptsTo (ab 0 + 3304#64) .full (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
        ptsTo (ab 0 + 3320#64) .full (leBytes128 (word128OfBytesLE hmacBs 128)) ∗
        ptsToUninit (ab 0 + 3336#64) 1424 ∗ ptsToUninit (ab 0 + 4760#64) 96 ∗
        ptsToUninit sretPtr 104 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
        m.Heap pa4 sa4 ∗ Frame)
      tailPost := by
  intro prk hmacBs
  have hhmac144 : hmacBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hbufPad
  have ab0_bnd : ∀ (off len : Nat), off + len ≤ 4856 →
      (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := fun off len h => by bv_omega
  dsimp only [PqHmac9]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_enter; ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hpack_hmac := pack_hmac144_at F (ab 0 + 3192#64) prk bufPad
    (by bv_omega) (ab0_bnd 3192 144 (by decide)) hbufPad
  dsimp only [PqHmac9] at hpack_hmac; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_hmac
  ir_sep_apply hpack_hmac
  ir_sep_apply (intro_ro_pqxdhInfo_of_ro hro362)
  ir_pure_left hinfoBnd
  ir_call (hkdfExpandMultiInfoSpec F (m.Heap pa4 sa4) (ab 0 + 3192#64) (ab 0 + 24#64)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (ab 0 + 4760#64) .full .full .discarded prk pqxdhInfoBytes 96)
  swap
  · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, by bv_omega, ab0_bnd 3192 144 (by decide),
      ab0_bnd 24 16 (by decide), hinfoBnd, by decide, ab0_bnd 4760 96 (by decide)⟩
  set okm := hkdfExpand F prk pqxdhInfoBytes 96
  have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
  ir_sep_apply (forget_u64 (ab 0 + 24#64)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id))
  ir_sep_apply (forget_u64 (ab 0 + 32#64) (BitVec.zeroExtend 64 46#32))
  ir_sep_apply (uninit_merge_off (ab 0) 24 8 8 (by decide))
  have hf_hmac9 : PqHmac9 (ab 0 + 56#64) hmacBs ⊢
      |==> (ptsToUninit (ab 0 + 56#64) 16 ∗ ptsToUninit (ab 0 + 72#64) 16 ∗
        ptsToUninit (ab 0 + 88#64) 16 ∗ ptsToUninit (ab 0 + 104#64) 16 ∗
        ptsToUninit (ab 0 + 120#64) 80) := by
    have hu := ptsToUninit_eq_segs (ab 0 + 56#64) [16, 16, 16, 16, 80] (by decide)
    simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hu
    rw [← split_hmac144_9_single (ab 0 + 56#64) hmacBs hhmac144, ← hu]
    exact forget_ptsTo (ab 0 + 56#64) hmacBs 144 hhmac144
  dsimp only [PqHmac9] at hf_hmac9; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_hmac9
  ir_sep_apply hf_hmac9
  ir_sep_apply (forget_hmacAt_entails F (ab 0 + 3192#64) prk)
  have hsp_3192 := ptsToUninit_eq_segs (ab 0 + 3192#64) [16, 16, 16, 16, 16, 16, 48] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp_3192
  ir_sep_rw [hsp_3192]
  ir_sep_rw [split_okm96 (ab 0 + 4760#64) okm hokm96]
  ir_sep_rw [split_sret104 sretPtr]
  simp only [BitVec.add_assoc, show (8 + 8 : Nat) = 16 from rfl]
  ir_steps; ir_enter; ir_steps
  ir_branch h192z; · exfalso; revert h192z; decide
  ir_enter; ir_steps; ir_enter; ir_steps
  ir_call (freeBlockNoRefundSpec m.Heap m.Block secBuf 192 pa4 sa4 m.freeStackNeed)
  ir_sep_apply (pq_forget_u64_3 (ab 0) 192#64 secBuf 128#64)
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  set q1_0 := word128OfBytesLE (okm.take 32) 0; set q1_1 := word128OfBytesLE (okm.take 32) 16
  set q2_0 := word128OfBytesLE ((okm.drop 32).take 32) 0
  set q2_1 := word128OfBytesLE ((okm.drop 32).take 32) 16
  set q3_0 := word128OfBytesLE ((okm.drop 64).take 32) 0
  set q3_1 := word128OfBytesLE ((okm.drop 64).take 32) 16
  have hf24 := pq_forget_6x16 (ab 0 + 24#64) q1_0 q1_1 q2_0 q2_1 q3_0 q3_1
  have hf3192 := pq_forget_6x16 (ab 0 + 3192#64) q1_0 q1_1 q3_0 q3_1 q2_0 q2_1
  have hf4760 := pq_forget_6x16 (ab 0 + 4760#64) q1_0 q1_1 q2_0 q2_1 q3_0 q3_1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf24 hf3192 hf4760
  ir_sep_apply hf24; ir_sep_apply hf3192; ir_sep_apply hf4760
  have hreclaim := ptsToUninit_eq_segs (ab 0) [24, 96, 80, 2992, 96, 48, 1424, 96] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hreclaim
  ir_sep_apply (Entails.of_eq hreclaim.symm)
  ir_sep_apply (pack_sret_ok m.Block sretPtr F sec128 okm rfl hsret104)
  ir_steps; ir_enter
  exact Entails.trans (by sep_cancel) hpost

private theorem bug10_stage2_b29_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (ab : Nat → BitVec 64)
    (sretPtr paramsPtr ctBoxPtr secBuf : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctRest pad6 pad64 : List (BitVec 8)) (selfSess : Bool)
    (physAvail slotsAvail pa4 sa4 : Nat)
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (haddr_ro362 : pl.atomAddr b10Ro362Id = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) (hsecNe : secBuf ≠ 0#64) (hsec192 : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 4856 ≤ 2 ^ 64) (hab_mod16 : (ab 0).toNat % 16 = 8)
    (hdecLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hterm : Kyber1024DecapsTerminates kpkSec) (hct1568 : ctRest.length = 1568)
    (hpar304 : paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6) (hpad64 : pad64.length = 64)
    (hpa4 : physAvail - pqxdhAcceptPhysNeed ≤ pa4) (hsa4 : slotsAvail - pqxdhAcceptSlotsNeed ≤ sa4)
    (heval_ok : bug10AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec (8#8 :: ctRest) none =
      .ok (pqxdhDeriveKeys F (List.replicate 32 0xff#8 ++
        (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
        (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
        (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList)))
    (post tailPost : List Val → SepProp)
    (hpost :
      ((AtomSep.sepExists fun pa => AtomSep.sepExists fun sa =>
        ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa⌝ ∗
        PqxdhAcceptResultOwn m.Block sretPtr .full
          (bug10AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec (8#8 :: ctRest) none) ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec none selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest) ∗ m.Heap pa sa) ∗
      ptsToUninit (ab 0) 4856 ∗ emp) ⊢ post []) :
    let sec128 := List.replicate 32 0xff#8 ++
      (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
      (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
      (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
    IRReaches bug10PqxdhAcceptIR (bug10AcceptCallees pl F kyberDecaps m) ab post 29
      [.i64 paramsPtr, .i64 sretPtr]
      (ctx ∗ ptsToU64 (ab 0) .full 192#64 ∗ ptsToU64 (ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (ab 0 + 16#64) .full 128#64 ∗ ptsToUninit (ab 0 + 24#64) 4832 ∗
        ptsToUninit sretPtr 104 ∗ ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗
        PqParamsKeysAt paramsPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk ∗
        KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
        ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗ ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP pad64 ∗
        PqParamsTailAt paramsPtr ctBoxPtr dqP selfSess pad6 ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest) ∗ m.Heap pa4 sa4)
      tailPost := by
  intro sec128
  have hsec128_len : sec128.length = 128 := by simp [sec128, List.Vector.toList_length]
  have ab0_bnd : ∀ (off len : Nat), off + len ≤ 4856 →
      (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := fun off len h => by bv_omega
  dsimp only [PqParamsTailAt]
  ir_enter; ir_steps; ir_enter
  dsimp only [RustBoxSliceOwn]
  ir_exists ctPtr; ir_pure_left ⟨hctBox16, _, hctNe, hctBnd⟩
  have hctLen1569 : (8#8 :: ctRest).length = 1569 := by simp [hct1568]
  simp only [hctLen1569, show ¬(1569 = 0) by decide, ↓reduceIte]
  ir_steps; ir_branch hctz; · exfalso; revert hctz; decide
  ir_enter
  rcases hct_eq : ctRest with _ | ⟨c0, cTail⟩; · simp [hct_eq] at hct1568
  have hcTail1567 : cTail.length = 1567 := by rw [hct_eq] at hct1568; simpa using hct1568
  have hsp_ct := split_ct_b0_c0 ctPtr dqCt 8#8 c0 cTail (by omega)
  ir_sep_rw [hsp_ct]
  ir_steps; ir_branch hb0ne; · exfalso; revert hb0ne; decide
  ir_enter; ir_steps; ir_branch hlenNe; · exfalso; revert hlenNe; decide
  ir_enter
  dsimp only [KemKeyPairOwn]; ir_pure_left ⟨hkem, hkpkPub, hkpkSec⟩
  ir_sep_apply (unpack_rustBoxSlice_nz (block := m.Block)
    ((paramsPtr + 0xc0#64) + 16#64) dqP kpkSec hkpkSec (by decide))
  ir_exists kpkSecPtr; ir_pure_left ⟨hkSecBox, _, hkSecNe, hkSecBnd⟩
  simp only [BitVec.add_assoc]
  ir_steps; ir_branch hskNe; · exfalso; revert hskNe; decide
  ir_enter
  rcases hk_eq : kpkSec with _ | ⟨k0, kTail⟩; · simp [hk_eq] at hkpkSec
  have hkTail3167 : kTail.length = 3167 := by rw [hk_eq] at hkpkSec; simpa using hkpkSec
  have hsp_kpk := split_bytes_hd kpkSecPtr dqP k0 kTail (by omega)
  have hsp_stk := ptsToUninit_eq_segs (ab 0 + 24#64) [1, 3167, 1, 1567, 32, 64] (by decide)
  simp only [pqSegSum, PqUninitSegs, BitVec.add_assoc, BitVec.reduceAdd] at hsp_stk
  ir_sep_rw [hsp_kpk]; ir_sep_rw [hsp_stk]
  ir_steps
  rw [show (ab 0 + BitVec.ofInt 64 24) ||| 1#64 = ab 0 + 25#64 by
    rw [show BitVec.ofInt 64 24 = 24#64 from rfl, orr_one_of_align16 _ (by bv_omega)]; bv_omega]
  ir_call (memcpyUninitSpec dqP kTail)
  swap; · exact ⟨by rw [hkTail3167]; rfl, ab0_bnd 25 3167 (by decide), by bv_omega⟩
  ir_pure_left _; ir_steps
  rw [show (ab 0 + BitVec.ofInt 64 3192) ||| 1#64 = ab 0 + 3193#64 by
    rw [show BitVec.ofInt 64 3192 = 3192#64 from rfl, orr_one_of_align16 _ (by bv_omega)]; bv_omega]
  ir_call (memcpyUninitSpec dqCt cTail)
  swap; · exact ⟨by rw [hcTail1567]; rfl, ab0_bnd 3193 1567 (by decide), by bv_omega⟩
  ir_pure_left _; ir_steps
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 32 k0) = k0 by bv_omega,
      show BitVec.truncate 8 (BitVec.zeroExtend 32 c0) = c0 by bv_omega]
  have hm_kpk := pq_join_byte_hd (ab 0) 24#64 k0 kTail (by omega)
  have hm_ct := pq_join_byte_hd (ab 0) 3192#64 c0 cTail (by omega)
  simp only [BitVec.reduceAdd] at hm_kpk hm_ct
  ir_sep_rw [hm_kpk]; ir_sep_rw [hm_ct]; ir_sep_rw [← hsp_kpk]; ir_sep_rw [← hsp_ct]
  ir_call (abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
      (ab 0 + 24#64) (ab 0 + 3192#64) (ab 0 + 4760#64)
      .full .full (k0 :: kTail) (c0 :: cTail)))
  swap
  · exact ⟨rfl, rfl, rfl, by simp [hkTail3167], by simp [hcTail1567], by rw [← hk_eq]; exact hterm,
      ab0_bnd 24 3168 (by decide), ab0_bnd 3192 1568 (by decide), ab0_bnd 4760 32 (by decide)⟩
  have hss32 : (kyberDecaps (k0 :: kTail) (c0 :: cTail)).length = 32 :=
    hdecLen _ _ (by simp [hkTail3167]) (by simp [hcTail1567])
  ir_call rustNoAllocShimSpec
  ir_sep_apply (forget_ptsTo (ab 0 + 24#64) (k0 :: kTail) 3168 (by simp [hkTail3167]))
  ir_sep_apply (forget_ptsTo (ab 0 + 3192#64) (c0 :: cTail) 1568 (by simp [hcTail1567]))
  ir_sep_apply (forget_ptsTo (ab 0 + 4760#64) (kyberDecaps (k0 :: kTail) (c0 :: cTail)) 32 hss32)
  ir_sep_apply (uninit_merge_off (ab 0) 4760 32 64 (by decide))
  ir_sep_rw [split_uninit96_6 (ab 0 + 4760#64)]
  simp only [BitVec.add_assoc]
  ir_sep_apply (uninit_split (ab 0 + 24#64) 176 2992 (by decide))
  ir_steps; ir_undef uSalt
  ir_sep_apply (show ctx ⊢ ctx ∗ HkdfSaltMem 0#64 .full none by dsimp only [HkdfSaltMem]; sep_perm)
  ir_call (hkdfExtractSpec F (m.Heap pa4 sa4) (ab 0 + 24#64) 0#64 secBuf .full .full none sec128)
  swap
  · exact ⟨rfl, rfl, rfl, by rw [hsec128_len]; rfl, by bv_omega,
      ab0_bnd 24 176 (by decide), by rw [hsec128_len]; omega, by rw [hsec128_len]; decide⟩
  set prk := hkdfExtractRawBytes F none sec128
  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none sec128
  dsimp only [HmacSha256Own, HmacSha256At]
  ir_exists bufPad; ir_pure_left ⟨_, _, hbufPad⟩
  ir_sep_rw [show ptsTo ((ab 0 + 24#64) + 32#64) .full (hmacSha256Bytes F prk [] bufPad) =
      ptsTo (ab 0 + 56#64) .full (hmacSha256Bytes F prk [] bufPad) by
    rw [show (ab 0 + 24#64) + 32#64 = ab 0 + 56#64 by bv_omega]]
  set hmacBs := hmacSha256Bytes F prk [] bufPad
  have hhmac144 : hmacBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hbufPad
  ir_sep_rw [split_hmac144_9_single (ab 0 + 56#64) hmacBs hhmac144]
  dsimp only [PqHmac9]
  ir_sep_apply (uninit_split (ab 0 + 3192#64) 144 1424 (by decide))
  ir_sep_rw [split_uninit144_9 (ab 0 + 3192#64)]
  ir_sep_apply (forget_ptsTo (ab 0 + 24#64) prk 32 hprk32)
  ir_sep_apply (uninit_split (ab 0 + 24#64) 16 16 (by decide))
  ir_sep_apply (forget_ptsTo secBuf sec128 128 hsec128_len)
  ir_sep_apply (uninit_merge secBuf 128 64 (by decide))
  ir_steps
  rw [bug10AcceptCallees_symAddr_13, haddr_ro362, show BitVec.zeroExtend 64 96#32 = 96#64 from rfl]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    show (24 : BitVec 64) + 176 = 200 from rfl, show (24 : BitVec 64) + 16 = 40 from rfl,
    show (3192 : BitVec 64) + 144 = 3336 from rfl, show (128 : Nat) + 64 = 192 from rfl,
    BitVec.add_assoc]
  have hf96 := pq_forget_6x16 (ab 0 + 4760#64) 0#128 0#128 0#128 0#128 0#128 0#128
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf96
  ir_sep_apply hf96
  have hrepack_kpkSec := pack_rustBoxSlice_nz (block := m.Block)
    (hdrPtr := (paramsPtr + 0xc0#64) + 16#64) (bufPtr := kpkSecPtr) dqP
    (bs := k0 :: kTail) (n := 3168) (by simp [hkTail3167]) (by decide)
    hkSecBox (by decide) hkSecNe hkSecBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack_kpkSec
  have hrepack_kem := pack_kemKeyPair (block := m.Block) (ptr := paramsPtr + 0xc0#64)
    dqP (ek := kpkPub) (dk := k0 :: kTail) hkem hkpkPub (by simp [hkTail3167])
  rw [show (paramsPtr + 0xc0#64) + 16#64 = paramsPtr + 0xd0#64 by bv_omega] at hrepack_kem
  have hrepack_rp := repack_recipientParams_none (block := m.Block)
    (ctBoxPtr := ctBoxPtr) (dqP := dqP) (ourIk := ourIk) (ourIdSk := ourIdSk)
    (ourSpkKp := ourSpkKp) (theirIk := theirIk) (theirEk := theirEk)
    (kpkPub := kpkPub) (kpkSec := k0 :: kTail) (selfSess := selfSess) hpar304 hpad64 hpad6
  have hrepack_ct := pack_rustBoxSlice_nz (block := m.Block)
    (hdrPtr := ctBoxPtr) (bufPtr := ctPtr) dqCt
    (bs := 8#8 :: c0 :: cTail) (n := 1569) (by simp [hcTail1567]) (by decide)
    hctBox16 (by decide) hctNe (by rw [← hctLen1569]; exact hctBnd)
  refine VDec.IR.IRReaches.conseq ?_
    (bug10_stage3_b42_ok (F := F) (kyberDecaps := kyberDecaps) (m := m) ab sretPtr secBuf
      sec128 bufPad pa4 sa4
      (RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub (k0 :: kTail) none selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: c0 :: cTail))
      post tailPost hro362 hsret104 hsecNe hab_bnd hab_mod16 hbufPad ?_)
  · dsimp only [PqHmac9, HkdfSaltMem, PqParamsTailAt] at hrepack_rp ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [hrepack_kpkSec, hrepack_kem, hrepack_rp, hrepack_ct]; sep_cancel
  · refine Entails.trans ?_ hpost
    rw [hk_eq, hct_eq] at heval_ok ⊢; rw [heval_ok]
    sep_frame
    refine Entails.trans ?_ (sepExists_intro _ pa4)
    refine Entails.trans ?_ (sepExists_intro _ sa4)
    exact pure_sepConj_intro_left ⟨hpa4, hsa4⟩ (by sep_cancel)

/-! ## 3. Top-Level Happy-Path `AbiCallOk` Theorem (`bug10_pqxdh_accept_sym_ok`) -/

local syntax "b10_dh_step " ident ident ident ident ident ident ident
    term:max term:max term:max term:max term:max term:max term:max term:max term:max tactic : tactic

local macro_rules
  | `(tactic| b10_dh_step $dh $hlen $buf $paIn $saIn $paOut $saOut $hpa $hsa $skPtr $pkPtr
      $sk $pk $hfail $secOff $remLen $sw) => do
    let mI := Lean.mkIdent `m; let abI := Lean.mkIdent `ab; let dqPI := Lean.mkIdent `dqP
    let ab0I := Lean.mkIdent `ab0_bnd; let secI := Lean.mkIdent `secBuf
    `(tactic| (
      ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec $mI ($abI 0 + 24#64)
          $skPtr $pkPtr $dqPI $dqPI $sk $pk $paIn $saIn))
      swap; · exact ⟨rfl, rfl, rfl, $ab0I 24 24 (by decide), $hpa, $hsa⟩
      let $dh : List (BitVec 8) := (x25519Ref ($sk).bytes ($pk).bytes).toList
      have $hlen : ($dh).length = 32 := (x25519Ref _ _).toList_length
      ir_sep_apply (unpack_curveAgr_ok ($abI 0 + 24#64) $sk $pk $hfail)
      ir_exists $buf; ir_pure_left ⟨_, _, hne, hbnd⟩
      simp only [BitVec.add_assoc]
      ir_steps; ir_branch hbr1; $sw; · exfalso; revert hbr1; decide
      ir_enter; ir_steps; ir_branch hbr2; · exfalso; revert hbr2; decide
      ir_enter; ir_branch hbr3; · exfalso; simp at hbr3
      ir_enter; ir_sep_apply (uninit_split ($secI + $secOff) 32 $remLen (by decide))
      simp only [BitVec.add_assoc]
      ir_call (memcpyUninitSpec .full $dh)
      swap; · exact ⟨$hlen, by bv_omega, by bv_omega⟩
      ir_pure_left _; ir_steps; ir_sep_apply (forget_ptsTo $buf $dh 32 $hlen)
      let $paOut : Nat := $paIn - mallocPhysCost 32
      let $saOut : Nat := $saIn - mallocSlotsCost 32
      ir_call (freeBlockNoRefundSpec ($mI).Heap ($mI).Block $buf 32 $paOut $saOut ($mI).freeStackNeed)
      clear hne hbnd))

/-- Symbol-addressed happy-path `AbiCallOk` contract for `Synthetic/Bug10`'s mutated
`<Pqxdh as Handshake>::accept`. -/
theorem bug10_pqxdh_accept_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
    (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
    (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hsym : pl.symAddr pqxdhAcceptSym = pl.atomAddr bug10PqxdhAcceptAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded bug10PqxdhAcceptAtom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (haddr_exp : pl.atomAddr b10ExpId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_ext : pl.atomAddr b10ExtId = pl.atomAddr hkdfExtractAtom.id)
    (haddr_ro362 : pl.atomAddr b10Ro362Id =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hnoVen : ∀ off, pl.veneerAt bug10PqxdhAcceptAtom.id off = none)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk)) :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
      (pqxdhAcceptSpecWith m.Heap m.Block bug10AcceptPre pqxdhBobPreDecapsOk
        (bug10AcceptEval F kyberDecaps) sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hsym]
  refine AbiCallOk.conseq
    (spec := pqxdhAcceptSpecWith m.Heap m.Block bug10AcceptPre pqxdhBobPreDecapsOk
      (bug10AcceptEval F kyberDecaps) sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m))
    hstack
    (fun _ => by
      dsimp only [pqxdhAcceptSpecWith]
      refine pure_sepConj_elim_left fun ⟨h8, h0, hal, h104, hpre, hterm, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h8, h0, hal, h104, hpre, hterm, Nat.le_trans hpNeed hpa, Nat.le_trans hsNeed hsa⟩
        Entails.rfl)
    (fun _ _ => by
      dsimp only [pqxdhAcceptSpecWith]
      refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
      refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl) ?_
  apply abiCallOk_absorb_ctx
  have hcallees := bug10AcceptCallees_ok F kyberDecaps m hpl hplCanon hnoVen haddr_exp haddr_ext
    hextCrypto hextSupp hcore hcrypto hro hrt hm hmemset hcanon
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug10PqxdhAcceptAtom bug10PqxdhAcceptMachCFG bug10PqxdhAcceptHints bug10PqxdhAcceptIR
    (bug10AcceptCallees pl F kyberDecaps m) _ 1 0 (pqxdhAcceptSubStack m)
    hcode bug10PqxdhAccept_decompiled bug10PqxdhAccept_all64 rfl rfl rfl
    (by dsimp only [pqxdhAcceptSpecWith]; rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  refine irFnOkWith_abiSret1 fun ab a8 a0 hallBnd => ?_
  dsimp only [pqxdhAcceptSpecWith, VDec.IR.allocasUninit, bug10PqxdhAcceptIR]
  ir_pure_left ⟨h8, h0, _, hsret104, hpre, hterm_imp, hpa0, hsa0⟩
  change a8 = sretPtr at h8; change a0 = paramsPtr at h0; subst a8; subst a0
  have hterm : Kyber1024DecapsTerminates kpkSec := hterm_imp (bug10PreDecapsOk_of_pre hpre)
  have heval_ok := bug10AcceptEval_of_pre (F := F) (kyberDecaps := kyberDecaps) (kpkSec := kpkSec) hpre
  obtain ⟨hcan, hdh1f, hdh2f, hdh3f, hopk, ctRest, hct, hct1568⟩ := hpre
  subst hopk; subst hct
  have hab_bnd : (ab 0).toNat + 4856 ≤ 2 ^ 64 := Nat.le_trans (hallBnd.1 0 4856 rfl).2 (by decide)
  have hab_mod16 : (ab 0).toNat % 16 = 8 := hallBnd.2.mod16 (off := 8) (by decide)
  have ab0_bnd : ∀ (off len : Nat), off + len ≤ 4856 →
      (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := fun off len h => by bv_omega
  have h192_le : mallocPhysCost 192 ≤ physAvail ∧ mallocSlotsCost 192 ≤ slotsAvail := by
    unfold pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed at *; omega
  ir_enter
  ir_sep_apply (uninit_split (ab 0) 760 4096 (by decide))
  ir_sep_apply (uninit_split (ab 0 + 760#64) 8 4088 (by decide))
  simp only [BitVec.add_assoc]; ir_steps
  ir_sep_apply (forget_u64 (ab 0 + 760#64) 0#64)
  ir_sep_apply (uninit_merge_off (ab 0) 760 8 4088 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 760 4096 (by decide))
  dsimp only [RecipientParamsOwn]; ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  ir_call (publicKeyIsCanonicalSpec (paramsPtr + 0xa0#64) dqP theirEk) with canRet
  swap; · exact ⟨rfl, by bv_omega⟩
  ir_pure_left hcanRet; simp only [hcan, ↓reduceIte] at hcanRet
  ir_steps; ir_branch hbz; · exfalso; rw [bit0_true_of_trunc32_eq_one hcanRet] at hbz; cases hbz
  ir_enter; ir_call rustNoAllocShimSpec; ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) with secBuf
  swap; · exact ⟨by decide, by decide, by decide, by decide, h192_le.1, h192_le.2⟩
  ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩
  have hsec192 : secBuf.toNat + 192 ≤ 2 ^ 64 := by simpa using hsecBnd
  ir_steps; ir_branch hoom; · exfalso; simp [hsecNe] at hoom
  set pa1 := physAvail - mallocPhysCost 192; set sa1 := slotsAvail - mallocSlotsCost 192
  have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by unfold pqxdhAcceptPhysNeed at *; omega
  have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by unfold pqxdhAcceptSlotsNeed at *; omega
  ir_enter
  ir_sep_apply (uninit_split (ab 0) 24 4832 (by decide))
  ir_sep_apply (uninit_split (ab 0) 16 8 (by decide))
  ir_sep_apply (uninit_split (ab 0 + 24#64) 24 4808 (by decide))
  ir_sep_apply (uninit_split secBuf 32 160 (by decide))
  dsimp only [KeyPairAt, IdentityKeyAt]; ir_pure_left _; simp only [BitVec.add_assoc]; ir_steps
  b10_dh_step dh1 hdh1_len dh1Buf pa1 sa1 pa2 sa2 hpa1_32 hsa1_32
    (paramsPtr + 0x60#64) (paramsPtr + 0x80#64) ourSpkKp.privateKey theirIk.publicKey
    hdh1f 32#64 128 (skip)
  have hpa2_32 : mallocPhysCost 32 ≤ pa2 := by unfold pqxdhAcceptPhysNeed at *; omega
  have hsa2_32 : mallocSlotsCost 32 ≤ sa2 := by unfold pqxdhAcceptSlotsNeed at *; omega
  ir_steps; ir_enter
  ir_sep_apply (pq_forget_dh24_off (ab 0) 24#64 dh1Buf)
  dsimp only [IdentityKeyPairAt]; ir_pure_left _
  b10_dh_step dh2 hdh2_len dh2Buf pa2 sa2 pa3 sa3 hpa2_32 hsa2_32
    (paramsPtr + 0x20#64) (paramsPtr + 0xa0#64) ourIdSk theirEk hdh2f 64#64 96 (skip)
  have hpa3_32 : mallocPhysCost 32 ≤ pa3 := by unfold pqxdhAcceptPhysNeed at *; omega
  have hsa3_32 : mallocSlotsCost 32 ≤ sa3 := by unfold pqxdhAcceptSlotsNeed at *; omega
  ir_steps; ir_enter
  ir_sep_apply (pq_forget_dh24_off (ab 0) 24#64 dh2Buf)
  b10_dh_step dh3 hdh3_len dh3Buf pa3 sa3 pa4 sa4 hpa3_32 hsa3_32
    (paramsPtr + 0x60#64) (paramsPtr + 0xa0#64) ourSpkKp.privateKey theirEk hdh3f 96#64 64 (swap)
  ir_sep_apply (pq_forget_dh24_off (ab 0) 24#64 dh3Buf)
  ir_sep_apply (uninit_merge_off (ab 0) 24 24 4808 (by decide))
  ir_sep_apply (merge_sec128_split secBuf dh1 dh2 dh3 hdh1_len hdh2_len hdh3_len)
  dsimp only [OptKeyPairAt]; ir_exists pad64; ir_pure_left ⟨_, hpad64⟩
  ir_steps; ir_branch hopk_eq; · exfalso; revert hopk_eq; decide
  simp only [BitVec.reduceZeroExtend, show (24 : Nat) + 4808 = 4832 from rfl,
    show (192#64 : BitVec 64).toNat = 192 from rfl]
  refine VDec.IR.IRReaches.conseq
    (by dsimp only [PqParamsKeysAt, PqParamsTailAt, IdentityKeyAt, RustBoxSliceOwn]; sep_perm)
    (bug10_stage2_b29_ok ab sretPtr paramsPtr ctBoxPtr secBuf dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctRest pad6 pad64 selfSess
      physAvail slotsAvail pa4 sa4 hro362 haddr_ro362 hsret104 hsecNe hsec192 hab_bnd hab_mod16
      hextCrypto.decaps_len hterm hct1568 hpar304 hpad6 hpad64
      (by unfold pqxdhAcceptPhysNeed at *; omega) (by unfold pqxdhAcceptSlotsNeed at *; omega)
      heval_ok _ _ (by dsimp only [VDec.Lift.abiCallPostSret, pqxdhAcceptSpecWith]; exact Entails.rfl))

end BugInjection.Proofs.Computational.SynPqxdh.Bug10Accept
