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
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewMutant
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.MainBridge5
import BugInjection.Proofs.Computational.Tier1a.FastPEParams

/-!
# `SignalMessage::new` Mutant Wiring & Certified Wire-Divergence Helpers

Image-free (`0` `Symbolic.*`) glue connecting `SignalMsgNewMutant` and
`Bug25ComputeMac` to `SingleCallExec`: wire-length bounds (`smNewOfMac_len_le`,
`bug25SmBuild_len_le`), turnkey `bug25_signal_message_new_sym_ok`, and certified
`decide +kernel` wire-divergence (`bug25_aliceSt0_send_ne_clean`).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring

open AtomSep (AbiCallOk CodeAtomLoaded Dfrac Entails GName SepPersistent SepProp)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (
  IdentityKey Mut OutgoingTripleRatchet PublicKey ShaCompress SignalMessage
  computeMac serializeContent
)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec
)
open CryptoVerification.E2E (firstMessageBody wirePrekey)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess partyAddress realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (
  serializeAddressesAtom serialize_addresses_atom_of_code_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewAtom)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (signalMessageNewSym)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  OtrValidAddrs SignalMessageBuilder otrEncryptPureWith signalMessageNewCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp (bug25ComputeMacAtom)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewMutant
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (
  aliceOtr0 aliceOtr0_spec aliceSendAddrs0
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  aliceInit0Pair cleanAliceSend0Pair helloBobBytes sendCoins0
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (
  mlkem768Hybrid mlkem768Hybrid_eq
)

/-! ## 1. Length Bounds & `Bug25` `SignalMessage::new` Adapter -/

/-- Pure `SignalMessageBuilder` for `Natural/Bug25`. -/
def bug25SmBuild (F : ShaCompress) : SignalMessageBuilder :=
  fun ver mk addrs srk ctr pctr ct sIk rIk pq =>
    (smNewOfMac (bug25ComputeMacFn F) ver mk addrs srk ctr pctr ct sIk rIk pq).1

private theorem bug25ComputeMacFn_length (F : ShaCompress) (sIk rIk : IdentityKey)
    (mk : BitVec 256) (msg : List (BitVec 8)) :
    (bug25ComputeMacFn F sIk rIk mk msg).length = 8 := by
  unfold bug25ComputeMacFn computeMac CryptoGames.HMAC.hmacSha256Trunc8
  rw [List.length_take, LibsignalBinary.Proofs.Protocol.CryptoHmacInit.hmacWith_length]; decide

theorem smNewOfMac_len_le
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) → List (BitVec 8))
    (hmac8 : ∀ sIk rIk mk msg, (macFn sIk rIk mk msg).length = 8)
    (ver : BitVec 8) (mk : BitVec 256) (addrs : Option (List (BitVec 8)))
    (srk : PublicKey) (ctr pctr : BitVec 32) (ct : List (BitVec 8))
    (sIk rIk : IdentityKey) (pq : List (BitVec 8))
    (hpq : pq.length ≤ 100) (haddr : ∀ a, addrs = some a → a.length ≤ 64) :
    (smNewOfMac macFn ver mk addrs srk ctr pctr ct sIk rIk pq).1.serialized.length ≤
      ct.length + 496 := by
  have hbf (t : Nat) (o : Option (List (BitVec 8))) (m : Nat)
      (hkt : (encodeKey t .lengthDelimited).length = 1) (ho : ∀ v, o = some v → v.length ≤ m) :
      (encodeBytesField t o).length ≤ m + 11 := by
    cases o with
    | none => simp [encodeBytesField]
    | some v =>
      unfold encodeBytesField encodeVarint; rw [List.length_append, List.length_append, hkt]
      have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10 (BitVec.ofNat 64 v.length)
      have := ho v rfl; omega
  have huf (t : Nat) (o : Option (BitVec 32)) (hkt : (encodeKey t .varint).length = 1) :
      (encodeUint32Field t o).length ≤ 11 := by
    cases o with
    | none => simp [encodeUint32Field]
    | some v =>
      unfold encodeUint32Field encodeVarint; rw [List.length_append, hkt]
      have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10 (v.zeroExtend 64); omega
  unfold smNewOfMac; dsimp only; rw [List.length_append, hmac8]
  unfold serializeContent protoSignalCodec; dsimp only
  simp only [List.length_cons, CryptoVerification.LibsignalProtoCodec.encode, List.length_append]
  have := hbf 1 (some srk.serialize) 33 (by decide) (by rintro _ ⟨rfl⟩; simp [PublicKey.serialize])
  have := huf 2 (some ctr) (by decide)
  have := huf 3 (some pctr) (by decide)
  have := hbf 4 (some ct) ct.length (by decide) (by rintro _ ⟨rfl⟩; omega)
  have := hbf 5 (if pq.isEmpty then none else some pq) 100 (by decide)
    (by intro v hv; cases pq.isEmpty <;> simp_all)
  have := hbf 6 addrs 64 (by decide) haddr
  omega

theorem bug25SmBuild_len_le (ver : BitVec 8) (mk : BitVec 256)
    (addrs : Option (List (BitVec 8))) (srk : PublicKey)
    (ctr pctr : BitVec 32) (ct : List (BitVec 8)) (sIk rIk : IdentityKey)
    (pq : List (BitVec 8))
    (hpq : pq.length ≤ 100) (haddr : ∀ a, addrs = some a → a.length ≤ 64) :
    (bug25SmBuild realCrypto.F ver mk addrs srk ctr pctr ct sIk rIk pq).serialized.length ≤
      ct.length + 496 :=
  smNewOfMac_len_le (bug25ComputeMacFn realCrypto.F)
    (bug25ComputeMacFn_length realCrypto.F) ver mk addrs srk ctr pctr ct sIk rIk pq hpq haddr

/-- Turnkey `SignalMessage::new` contract for `Natural/Bug25`. -/
theorem bug25_signal_message_new_sym_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hcode_new : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl)
    (hcode_ser : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hcode_mac : ctx ⊢ CodeAtomLoaded bug25ComputeMacAtom pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q
      phdrAddr phnum γ).Ctx)
    (hsym_new : pl.symAddr signalMessageNewSym = pl.atomAddr signalMessageNewAtom.id := by decide)
    (hmac_addr : pl.atomAddr
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId =
      pl.atomAddr bug25ComputeMacAtom.id := by decide)
    (hnoVen_new : ∀ off, pl.veneerAt signalMessageNewAtom.id off = none)
    (hnoVen_mac : ∀ off, pl.veneerAt bug25ComputeMacAtom.id off = none) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    ∀ (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
        remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
      (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8)
      (macKey : BitVec 256) (addrOwn : SepProp)
      (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
      (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
      (localIk remoteIk : IdentityKey) (pa sa : Nat),
      OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn →
      AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
        (signalMessageNewCallSpec realCrypto.F m.Heap m.Block macKeyPtr
          localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
          pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
          addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk
          remoteIk pa sa
          (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
          (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
          cliSpqrSendBudgets.signalMsgNewStack (bug25SmBuild realCrypto.F)) := by
  intro onExit m macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
    remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
    addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hwire_ext := LibsignalBinary.Proofs.Cli.LinkExtProtocol1.protocolExtWire_of_loaded
    hrt hrt_ctx hwire (nonProtocol_to_wire hnp) m hm
    (by rw [show m.reallocStackNeed = 4960 from rfl]; decide)
  have hsha := LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cli_sha256_compress_of_nonProtocol
    hfull i Q sp0 γ hnp hm
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hpk := fun pkPtr dq pk pa' sa' =>
    LibsignalBinary.Proofs.Protocol.CoreCurve.public_key_serialize_sym_ok m pkPtr dq pk pa' sa'
      hfull.protocolFull.core hrt hprot.core hrt_ctx hm
  have hcore_ok := signal_message_new_mutant_core_ok
    (bug25ComputeMacFn realCrypto.F) (bug25ComputeMacFn_length realCrypto.F)
    m macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
    remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
    addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa
    sa (haddr.imp id Or.inl) hcode_new hnoVen_new
    (fun pa' sa' => hrt.rust_alloc_ok m pa' sa' hrt_ctx hm)
    (fun ptr sz pa' sa' =>
      LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
        m ptr sz pa' sa' hfull.protocolFull.core hrt_ctx hm)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    hpk hmc
    (fun val vecPtr bufPtr cap bs =>
      LibsignalBinary.Proofs.Protocol.CodecsProst1.prost_encode_varint_cap_code_ok
        val vecPtr bufPtr cap bs
        (Entails.trans hprot.codecsCore
          (by unfold LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx
              sep_cancel)))
    (fun sr sIk rIk mkPtr msgPtr dqS dqR dqK dqM sIkV rIkV mkV msgV pa' sa' => by
      rw [hmac_addr]
      exact bug25_compute_mac_ok realCrypto.F m sr sIk rIk mkPtr msgPtr dqS dqR
        dqK dqM sIkV rIkV mkV msgV pa' sa' hcode_mac hnoVen_mac
        (fun ptr pa1 sa1 => hrt.rust_dealloc_block_ok m ptr 33 pa1 sa1 hrt_ctx hm)
        hpk hsha hmc hms
        (fun pa1 sa1 outPtr keyPtr dqKey key =>
          LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit.hmac_new_from_slice_atom_ok
            realCrypto.F (m.Heap pa1 sa1) outPtr keyPtr dqKey key hprot.crypto
            hfull.protocolFull.core.no_veneers (hsha pa1 sa1) hmc hms))
    (fun sr sP rP dqS dqR sN rN sD rD pa' sa' =>
      serialize_addresses_atom_of_code_ok m sr sP rP dqS dqR sN rN sD rD pa' sa'
        hfull.protocolFull.core hrt hwire_ext hprot.core hcode_ser hrt_ctx hm)
    (fun ptr dq hdr =>
      LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.wire_signal_message_encoded_len_ctx_ok
        ptr dq hdr hprot.codecsCore)
  rw [hsym_new]
  refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hcore_ok
  · dsimp only [OtrEncryptMutant.signalMessageNewCallSpecOf, signalMessageNewCallSpec,
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c.smNewStackNeed, cliSpqrSendBudgets]
    rw [show m.mallocStackNeed = 4880 from rfl, show m.freeStackNeed = 1680 from rfl]; decide
  · exact Entails.rfl
  · dsimp only [OtrEncryptMutant.signalMessageNewCallSpecOf, signalMessageNewCallSpec,
      bug25SmBuild, smNewOfMac]
    exact Entails.rfl

/-! ## 2. Certified Fast Wire-Divergence Check (`FastPEParams` + `decide +kernel`) -/

/-- Evaluable `OutgoingTripleRatchet` extracted from `aliceInit0Pair`. -/
noncomputable def aliceOtr0Fast : Option (OutgoingTripleRatchet (List (BitVec 8))) :=
  match (Mut.exec OutgoingTripleRatchet.fromSessionState aliceInit0Pair.2.session).1 with
  | .ok otr => some otr
  | .error _ => none

theorem aliceOtr0Fast_eq : aliceOtr0Fast = some aliceOtr0 := by
  unfold aliceOtr0Fast; rw [aliceOtr0_spec.1]

/-- Evaluable `send` wire output under any computable `smBuild`. -/
noncomputable def aliceSt0SendWireFast
    (smBuild : ShaCompress → SignalMessageBuilder) : Option (List (BitVec 8)) :=
  match aliceOtr0Fast with
  | none => none
  | some otr =>
    match otrEncryptPureWith FastPEParams.sha256CompressFast mlkem768Hybrid
        (smBuild FastPEParams.sha256CompressFast) otr helloBobBytes
        FastPEParams.partyAddrsAB (coinsTapePad sendCoins0.toList) with
    | .error _ => none
    | .ok (sm, _) =>
      some (wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session sm)

theorem aliceSendAddrs0_eq_partyAddrsAB : aliceSendAddrs0 = FastPEParams.partyAddrsAB := by
  have h1 := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_send_for
    realPEParams (partyAddress .A) (partyAddress .B)
    LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress .A
  have h2 := FastPEParams.fastSendAddrs_eq realPEParams .A
  dsimp only [FastPEParams.fastSendAddrs] at h2
  exact h1.trans h2.symm

private theorem bug25_aliceSt0_send_fast_ne :
    (aliceSt0SendWireFast bug25SmBuild == some cleanAliceSend0Pair.2) = false := by
  decide +kernel

theorem bug25_aliceSt0_send_ne_clean
    {smMut : SignalMessage} {otrMut : OutgoingTripleRatchet (List (BitVec 8))}
    (heval : otrEncryptPureWith realCrypto.F realPqxdhPrims.K
      (bug25SmBuild realCrypto.F) aliceOtr0 helloBobBytes aliceSendAddrs0
      (coinsTapePad sendCoins0.toList) = .ok (smMut, otrMut)) :
    wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session
      smMut ≠ cleanAliceSend0Pair.2 := by
  have hne := bug25_aliceSt0_send_fast_ne
  have hf : aliceSt0SendWireFast bug25SmBuild =
      some (wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session smMut) := by
    unfold aliceSt0SendWireFast
    rw [aliceOtr0Fast_eq, ← aliceSendAddrs0_eq_partyAddrsAB,
      FastPEParams.sha256CompressFast_eq, mlkem768Hybrid_eq]
    dsimp only
    change (match otrEncryptPureWith realCrypto.F realPqxdhPrims.K
        (bug25SmBuild realCrypto.F) aliceOtr0 helloBobBytes aliceSendAddrs0
        (coinsTapePad sendCoins0.toList) with
      | .error _ => none
      | .ok (sm, _) =>
        some (wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session sm)) = _
    rw [heval]
  intro hEq; rw [hf, hEq, beq_self_eq_true] at hne; exact Bool.noConfusion hne

end BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring
