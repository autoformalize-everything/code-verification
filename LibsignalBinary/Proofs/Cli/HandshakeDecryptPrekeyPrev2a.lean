/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d

/-!
# `message_decrypt_prekey` Archived-Session Sub-Atoms & Tag Dispatch (`Cli.HandshakeDecryptPrekeyPrev2a`)

Provides the 9 carved sub-atoms of `messageDecryptPrekeyClosureAtom` (`+0x1db4..+0x2cf0`), `.rodata`
and jump-table helpers, `MdpMergeSavedRegs`, and the shared tag-dispatch lemmas
(`mdp_step_tag_from_2154` / `mdp_step_tag_from_2148`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToU128 StackBelow regsOwn Reaches
  pers_dup sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left ptsTo_append
)
open AtomSep.ObjLink (
  CodeAtom RODataAtomLoaded LinkPlacement
  roDataAtomLoaded_noRelocs roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Generated.Cli (
  cst8_off10Atom cst8_off10AtomId
  cst8_off18Atom cst8_off18AtomId
  cst8_off50Atom cst8_off50AtomId
  libsignal_cli_handshake_cst16_off0Atom
  libsignal_cli_handshake_cst16_off10Atom
  libsignal_cli_handshake_cst16_off20Atom
  libsignal_cli_handshake_cst16_off20AtomId
  libsignal_cli_handshake_cst16_off50AtomId
  libsignal_cli_handshake_cst16_off70AtomId
  libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn vecNoneNicheWord)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliHandshakeDataCtxPart1 CliHandshakeDataCtxPart3
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne checkSubCodeAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom messageDecryptPrekeyJtAtom
  hrm_ctx_hs_data1 hrm_ctx_hs_data3 hrm_ctx_mdp_jt ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (leBytes64_word64_exact leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  hrm_ctx_hs_cst16_20 SimdV10To15Eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd liftMdpAtomOk reaches_with_mdpSub StripMdpSub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  decodeVarint_tag_byte
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (handshake_decode_varint_some_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (chainMergeSubStack chainMergeSubStack_bounds)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (reaches_cursor_bd)

attribute [local simp]
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30

/-! ## 1. Sub-Atom Windows (`+0x1e38..+0x2658`) -/

@[expose] def mdpPrev1e38Atom : CodeAtom :=
  { id := { unit := "__mdp_prev", idx := 0x1e38 }, align := 4
    bytes := [0x52800309#32, 0xf940767a#32, 0x912503f8#32, 0x9b096908#32, 0xaa1f03f9#32, 0x91052315#32, 0x5280003c#32, 0xf90067e8#32,
      0x90000008#32, 0x3dc00100#32, 0x90000008#32, 0x3d8037e0#32, 0x3dc00100#32, 0x90000008#32, 0x3d8027e0#32, 0x3dc00100#32,
      0x90000008#32, 0xfd400108#32, 0x90000008#32, 0xfd400109#32, 0x3d801fe0#32, 0x14000011#32, 0xf941f3e8#32, 0x52800609#32,
      0x3dc002e0#32, 0x9b0922c8#32, 0x910006c9#32, 0x3d800100#32, 0x3dc006e0#32, 0xf901f7e9#32, 0x3d800500#32, 0x3dc00ae0#32,
      0x3d800900#32, 0xf94067e8#32, 0x9100635a#32, 0x91000739#32, 0xeb08035f#32, 0x54007040#32, 0xa940a748#32, 0x6f00e400#32,
      0x9280000a#32, 0x5280010b#32, 0x912503fb#32, 0x912a83f7#32, 0xf904a3ff#32, 0xf9049be8#32, 0x912503e8#32, 0x3c810300#32,
      0x3c828300#32, 0x3d801100#32, 0x3c858100#32, 0x3c870300#32, 0x3dc037e0#32, 0xf9049fe9#32, 0x3c888100#32, 0x9124c3e8#32,
      0xf904a7fc#32, 0xf904b3fc#32, 0xf904bffc#32, 0xf90537ea#32, 0xa9007ebf#32, 0xf904cbeb#32, 0xf904d7fc#32, 0xf9051fea#32,
      0xf904e3fc#32, 0xf81683a8#32, 0xb50010a9#32].flatMap leBytes32
    relocs := [
      { offset := 0x20, kind := .adrpHi21, target := .atom libsignal_cli_handshake_cst16_off20AtomId 0, addend := 0 },
      { offset := 0x24, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_cst16_off20AtomId 0, addend := 0 },
      { offset := 0x28, kind := .adrpHi21, target := .atom libsignal_cli_handshake_cst16_off50AtomId 0, addend := 0 },
      { offset := 0x30, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_cst16_off50AtomId 0, addend := 0 },
      { offset := 0x34, kind := .adrpHi21, target := .atom libsignal_cli_handshake_cst16_off70AtomId 0, addend := 0 },
      { offset := 0x3c, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_cst16_off70AtomId 0, addend := 0 },
      { offset := 0x40, kind := .adrpHi21, target := .atom cst8_off18AtomId 0, addend := 0 },
      { offset := 0x44, kind := .ldst64Lo12, target := .atom cst8_off18AtomId 0, addend := 0 },
      { offset := 0x48, kind := .adrpHi21, target := .atom cst8_off10AtomId 0, addend := 0 },
      { offset := 0x4c, kind := .ldst64Lo12, target := .atom cst8_off10AtomId 0, addend := 0 }] }

@[expose] def mdpPrev1f80Atom : CodeAtom :=
  { id := { unit := "__mdp_prev", idx := 0x1f80 }, align := 4
    bytes := [0x911fc3e0#32, 0x9115c3e1#32, 0x52802802#32, 0x94000000#32, 0x91006300#32, 0x911fc3e1#32, 0x52802802#32, 0xf9049bf9#32,
      0x94000000#32, 0xb94a8be8#32, 0x52800049#32, 0xf904a3fb#32, 0xf904a7f6#32, 0x7100011f#32, 0xf904abf7#32, 0x1a880128#32,
      0xb940bbe9#32, 0x6b09011f#32, 0x54000541#32].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x20, kind := .call26, target := .sym "memcpy" false, addend := 0 }] }

@[expose] def mdpPrev2070Atom : CodeAtom :=
  { id := { unit := "__mdp_prev", idx := 0x2070 }, align := 4
    bytes := [0xd28000c8#32, 0x910f03e0#32, 0x912503e3#32, 0xf2f00008#32, 0x912a83e4#32, 0x90000001#32, 0x91000021#32, 0x52800102#32,
      0xb90aabe9#32, 0xf90553e8#32, 0x94000000#32, 0xf941f7f6#32, 0xf941efe8#32, 0x912a83f7#32, 0xeb0802df#32, 0x54000061#32,
      0x910f63e0#32, 0x94000000#32, 0xad4006e0#32, 0x52800609#32, 0xf941f3e8#32, 0x3dc00ae2#32, 0x9b0922c8#32, 0x910006c9#32,
      0x912503e0#32, 0xad000500#32, 0x3d800902#32, 0xf901f7e9#32, 0x94000000#32, 0xf94067e8#32, 0x9100635a#32, 0x91000739#32,
      0xeb08035f#32, 0x54ffeee1#32, 0x140002f7#32].flatMap leBytes32
    relocs := [
      { offset := 0x14, kind := .adrpHi21, target := .atom cst8_off50AtomId 0, addend := 0 },
      { offset := 0x18, kind := .addLo12, target := .atom cst8_off50AtomId 0, addend := 0 },
      { offset := 0x28, kind := .call26, target := .atom rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId 0, addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }] }

@[expose] def mdpPrevMergeCoreAtom : CodeAtom :=
  { id := { unit := "__mdp_prev", idx := 0x20fc }, align := 4
    bytes := [0xf944cbe8#32, 0x52800d09#32, 0x3dc00ee0#32, 0x9b0922c8#32, 0x3d800d00#32, 0x3dc012e0#32, 0x3d801100#32, 0x3dc016e0#32,
      0x3d801500#32, 0xf94583e9#32, 0xf9003109#32, 0x910006c9#32, 0x3dc002e0#32, 0x3d800100#32, 0x3dc006e0#32, 0x3d800500#32,
      0x3dc00ae0#32, 0x3d800900#32, 0xf904cfe9#32, 0xf85683a8#32, 0xf9400508#32, 0xb40025e8#32, 0xd10263a0#32, 0x94000000#32,
      0xaa0103f6#32, 0x37004ce0#32, 0xd360fec8#32, 0xb5002328#32, 0x92400ac0#32, 0xf100181f#32, 0x54002362#32, 0x53037ec1#32,
      0x34002381#32, 0x51000428#32, 0x7100391f#32, 0x54000828#32, 0x9000000b#32, 0x9100016b#32, 0x10000089#32, 0x3868696a#32,
      0x8b0a0929#32, 0xd61f0120#32, 0xb50034c0#32, 0xd10263a0#32, 0x94000000#32, 0x360015c0#32, 0xb4fffca1#32, 0x140001a9#32,
      0x91018301#32, 0xd10263a2#32, 0x94000000#32, 0xb4fffc00#32, 0x14000168#32, 0xb5002e00#32, 0xd10263a0#32, 0x94000000#32,
      0x36000e80#32, 0xb4fffb41#32, 0x14000173#32, 0x9101e301#32, 0xd10263a2#32, 0x94000000#32, 0xb4fffaa0#32, 0x14000142#32,
      0xf944ebe8#32, 0xb100051f#32, 0x54000141#32, 0x3dc037e0#32, 0x52800108#32, 0xf904ebff#32, 0xf904effc#32, 0xa90a7f1f#32,
      0xa90bff1f#32, 0xf904fbfc#32, 0xf90507e8#32, 0x3d803760#32, 0x91024301#32, 0xd10263a2#32, 0x94000000#32, 0xb4fff880#32,
      0x14000143#32, 0xf94537e8#32, 0xb100051f#32, 0x540000a1#32, 0xf90537ff#32, 0xf9053bfc#32, 0xf9053fff#32, 0xb90a83ff#32,
      0xf100081f#32, 0x540033e1#32, 0xd10263a0#32, 0x94000000#32, 0x36000a40#32, 0xb4fff6c1#32, 0x140001cc#32, 0x9100c301#32,
      0xd10263a2#32, 0x94000000#32, 0xb4fff620#32, 0x1400018c#32, 0xd10263a2#32, 0x52800c83#32, 0x94000000#32, 0xb4fff580#32,
      0x140000da#32, 0x91006301#32, 0xd10263a2#32, 0x94000000#32, 0xb4fff4e0#32, 0x14000173#32, 0x912503e1#32, 0xd10263a2#32,
      0x94000000#32, 0xb4fff440#32, 0x14000155#32, 0xf100081f#32, 0x540022c1#32, 0xd10243a8#32, 0x3dc037e0#32, 0xd10243a1#32,
      0xa9017d1f#32, 0x52800108#32, 0xd10263a2#32, 0xa93773bf#32, 0xa9397fbc#32, 0xa93a23bf#32, 0x3d806ae0#32, 0x94000000#32,
      0xb5002fc0#32, 0xad4d06e0#32, 0xf85d03a8#32, 0xf944cff6#32, 0xf90583e8#32, 0xf944c7e8#32, 0xad0206e0#32, 0xad4b0ae0#32,
      0xeb0802df#32, 0xad000ae0#32, 0xad4c06e0#32, 0xad0106e0#32, 0x54ffee81#32, 0x91012300#32, 0x94000000#32, 0x17ffff71#32,
      0xf9451fe8#32, 0xb100051f#32, 0x540000e1#32, 0xf9051fff#32, 0xf90523fc#32, 0xf90527ff#32, 0xb90a53ff#32, 0xf9052fff#32,
      0xb90a63ff#32, 0xf100081f#32, 0x540029e1#32, 0xd10263a0#32, 0x94000000#32, 0x36000800#32, 0xb4ffeea1#32, 0x140001d7#32,
      0xb5001a00#32, 0xd10263a0#32, 0x94000000#32, 0x360010c0#32, 0xb4ffede1#32, 0x140000d3#32, 0xb5002200#32, 0xd10263a0#32,
      0x94000000#32, 0x36001040#32, 0xb4ffed21#32, 0x14000113#32, 0xb90a8fe1#32, 0x17ffff66#32].flatMap leBytes32
    relocs := [
      { offset := 0x5c, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x90, kind := .adrpHi21, target := .atom libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId 0, addend := 0 },
      { offset := 0x94, kind := .addLo12, target := .atom libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId 0, addend := 0 },
      { offset := 0xb0, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0xdc, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0xf4, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x138, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x16c, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x184, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x198, kind := .call26, target := .atom rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x1ac, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x1c0, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x1fc, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x238, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, addend := 0 },
      { offset := 0x270, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x288, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x2a0, kind := .call26, target := .atom rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }] }
#derive_code_word_tree mdpPrevMergeCoreAtom

@[expose] def mdpPrevVerAtom : CodeAtom :=
  { id := { unit := "__mdp_prev", idx := 0x2468 }, align := 4
    bytes := [0xb90a8be1#32, 0x17ffff37#32].flatMap leBytes32
    relocs := [] }

@[expose] def mdpPrevRegsAtom : CodeAtom :=
  { id := { unit := "__mdp_prev", idx := 0x25a0 }, align := 4
    bytes := [0xb90a97e1#32, 0x17fffee9#32, 0xb90a93e1#32, 0x17fffee7#32].flatMap leBytes32
    relocs := [] }

@[expose] def mdpPrevExitAtom : CodeAtom :=
  { id := { unit := "__mdp_prev", idx := 0x260c }, align := 4
    bytes := [0xf944a3fb#32, 0xf944a7f6#32, 0x911fc3e0#32, 0xf944abf7#32, 0x91006301#32, 0x52802802#32, 0x94000000#32, 0xb100077f#32,
      0x54002740#32, 0x911ac3e0#32, 0x911fc3e1#32, 0x52802802#32, 0x94000000#32, 0x9115c3e0#32, 0x911ac3e1#32, 0x52802802#32,
      0x94000000#32, 0xb1000b7f#32, 0x54ffc961#32].flatMap leBytes32
    relocs := [
      { offset := 0x18, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x30, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x40, kind := .call26, target := .sym "memcpy" false, addend := 0 }] }

set_option maxRecDepth 200000 in
theorem mdpPrev1e38Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpPrev1e38Atom 0x1e38 = true := by decide

set_option maxRecDepth 200000 in
theorem mdpPrev1f80Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpPrev1f80Atom 0x1f80 = true := by decide

set_option maxRecDepth 200000 in
theorem mdpPrev2070Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpPrev2070Atom 0x2070 = true := by decide

set_option maxRecDepth 200000 in
theorem mdpPrevMergeCoreAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpPrevMergeCoreAtom 0x20fc = true := by decide

set_option maxRecDepth 200000 in
theorem mdpPrevVerAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpPrevVerAtom 0x2468 = true := by decide

set_option maxRecDepth 200000 in
theorem mdpPrevRegsAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpPrevRegsAtom 0x25a0 = true := by decide

set_option maxRecDepth 200000 in
theorem mdpPrevExitAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpPrevExitAtom 0x260c = true := by decide

/-! ## 2. `.rodata` Projections, `StripMdpSub` Instances, & Jump-Table Extraction -/

instance (priority := 90) stripMdpSub_discPtsTo {ctx : SepProp} {p : BitVec 64} {bs : List (BitVec 8)} :
    StripMdpSub ctx (ptsTo p .discarded bs) emp := ⟨by sep_cancel⟩

instance (priority := 90) stripMdpSub_disc64 {ctx : SepProp} {p : BitVec 64} {v : BitVec 64} :
    StripMdpSub ctx (ptsToU64 p .discarded v) emp := ⟨by dsimp only [ptsToU64]; sep_cancel⟩

instance (priority := 90) stripMdpSub_disc128 {ctx : SepProp} {p : BitVec 64} {v : BitVec 128} :
    StripMdpSub ctx (ptsToU128 p .discarded v) emp := ⟨by dsimp only [ptsToU128]; sep_cancel⟩

theorem hrm_ctx_cst8_10_u64 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr cst8_off10AtomId) .discarded (word64OfBytesLE cst8_off10Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr cst8_off10Atom.id) .discarded cst8_off10Atom.bytes :=
    Entails.trans (hrm_ctx_hs_data1 h) (Entails.trans
      (by unfold CliHandshakeDataCtxPart1; sep_cancel) (roDataAtomLoaded_noRelocs rfl (by decide)))
  dsimp only [ptsToU64]
  rwa [leBytes64_word64_exact (xs := cst8_off10Atom.bytes) (by decide)]

theorem hrm_ctx_cst8_18_u64 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr cst8_off18AtomId) .discarded (word64OfBytesLE cst8_off18Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr cst8_off18Atom.id) .discarded cst8_off18Atom.bytes :=
    Entails.trans (hrm_ctx_hs_data1 h) (Entails.trans
      (by unfold CliHandshakeDataCtxPart1; sep_cancel) (roDataAtomLoaded_noRelocs rfl (by decide)))
  dsimp only [ptsToU64]
  rwa [leBytes64_word64_exact (xs := cst8_off18Atom.bytes) (by decide)]

theorem hrm_ctx_cst8_50_bytes {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst8_off50AtomId) .discarded cst8_off50Atom.bytes :=
  Entails.trans (hrm_ctx_hs_data1 h) (Entails.trans
    (by unfold CliHandshakeDataCtxPart1; sep_cancel)
    (roDataAtomLoaded_noRelocs (atom := cst8_off50Atom) rfl (by decide)))

theorem hrm_ctx_hs_cst16_20_u128 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off20Atom.bytes 0) := by
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off20Atom.bytes) (by decide)]
  exact hrm_ctx_hs_cst16_20 h

theorem hrm_ctx_hs_cst16_50_u128 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliHrmPlacement pl) (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off0Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id) .discarded
      libsignal_cli_handshake_cst16_off0Atom.bytes :=
    Entails.trans (hrm_ctx_hs_data3 h) (Entails.trans
      (by unfold CliHandshakeDataCtxPart3; sep_cancel) (roDataAtomLoaded_noRelocs rfl (by decide)))
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off0Atom.bytes) (by decide)]
  change ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId) .discarded _
  rwa [show pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId =
    pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id from hpl.shf_libsignal_cli_handshake_cst16_off50]

theorem hrm_ctx_hs_cst16_70_u128 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliHrmPlacement pl) (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off10Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id) .discarded
      libsignal_cli_handshake_cst16_off10Atom.bytes :=
    Entails.trans (hrm_ctx_hs_data3 h) (Entails.trans
      (by unfold CliHandshakeDataCtxPart3; sep_cancel) (roDataAtomLoaded_noRelocs rfl (by decide)))
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off10Atom.bytes) (by decide)]
  change ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId) .discarded _
  rwa [show pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId =
    pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id from hpl.shf_libsignal_cli_handshake_cst16_off70]

theorem cst16_20_u128_split (addr : BitVec 64) :
    ptsToU128 addr .full (word128OfBytesLE libsignal_cli_handshake_cst16_off20Atom.bytes 0) =
      (ptsToU64 addr .full 0#64 ∗ ptsToU64 (addr + 8#64) .full vecNoneNicheWord) := by
  dsimp only [ptsToU128]
  rw [show leBytes128 (word128OfBytesLE libsignal_cli_handshake_cst16_off20Atom.bytes 0) =
    leBytes64 0#64 ++ leBytes64 vecNoneNicheWord by decide, ← ptsToU64_pair_eq]

private theorem mdp_jt_slice_eq {idx : Nat} (hle : idx ≤ 14) :
    idx + 1 ≤ messageDecryptPrekeyJtAtom.size ∧
    (messageDecryptPrekeyJtAtom.bytes.drop idx).take 1 =
      [messageDecryptPrekeyJtAtom.bytes.getD idx 0#8] := by
  have hdec : ∀ i : Nat, i ≤ 14 →
      i + 1 ≤ messageDecryptPrekeyJtAtom.size ∧
      (messageDecryptPrekeyJtAtom.bytes.drop i).take 1 =
        [messageDecryptPrekeyJtAtom.bytes.getD i 0#8] := by decide
  exact hdec idx hle

theorem reaches_with_mdp_jt_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx ctxSub P : SepProp} [SepPersistent ctxSub] {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (idx : Nat) (hle : idx ≤ 14)
    (hsub_ctx : ctxSub ⊢ ctx)
    (hk :
      let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpPrevMergeCoreAtom.id 0x20fc
      Reaches onExit pc
        (ctxSub ∗ ptsTo (plSub.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId +
          BitVec.ofNat 64 idx) .discarded [messageDecryptPrekeyJtAtom.bytes.getD idx 0#8] ∗ P) post) :
    Reaches onExit pc (ctxSub ∗ P) post := by
  obtain ⟨hsz, htake⟩ := mdp_jt_slice_eq hle
  let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpPrevMergeCoreAtom.id 0x20fc
  have haddr : plSub.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId =
      pl.atomAddr messageDecryptPrekeyJtAtom.id :=
    shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id mdpPrevMergeCoreAtom.id
      messageDecryptPrekeyJtAtom.id 0x20fc (by decide)
  have hslice : RODataAtomLoaded messageDecryptPrekeyJtAtom pl ⊢
      ptsTo (plSub.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId +
        BitVec.ofNat 64 idx) .discarded [messageDecryptPrekeyJtAtom.bytes.getD idx 0#8] := by
    rw [haddr, ← htake]; exact roDataAtomLoaded_extract_slice hsz
  have hro := Entails.trans hsub_ctx (Entails.trans (hrm_ctx_mdp_jt hctx) hslice)
  have hdup := Entails.trans (Entails.of_eq (pers_dup ctxSub)) (sepConj_mono_right ctxSub hro)
  exact Reaches.mono_pre (Entails.trans (sepConj_mono_left P hdup) (Entails.of_eq (sepConj_assoc _ _ _))) hk

/-! ## 3. Invariant Register Bundle (`MdpMergeSavedRegs`) & Shared Tag-Dispatch Lemmas -/

/-- Callee-saved register bundle preserved across the `+0x2148` `SessionStructure` merge loop. -/
@[expose] def MdpMergeSavedRegs (rb0 : MachineRegs) (a : MdpArgs) (prevBuf : BitVec 64) (r : MachineRegs) : Prop :=
  let spF := rb0.sp - 0xcf0#64
  r.sp = spF ∧
  r.x19 = a.futPtr ∧
  r.x20 = a.pollSretPtr ∧
  r.x21 = spF + 0xa88#64 ∧
  r.x23 = spF + 0xaa0#64 ∧
  r.x24 = spF + 0x940#64 ∧
  r.x25 = 0#64 ∧
  r.x26 = prevBuf ∧
  r.x27 = spF + 0x940#64 ∧
  r.x28 = 1#64 ∧
  r.x29 = spF + 0xc90#64 ∧
  SimdV10To15Eq rb0 r

theorem mdpMergeSavedRegs_upd {rb0 : MachineRegs} {a : MdpArgs} {prevBuf : BitVec 64}
    {r1 : MachineRegs} (r2 : MachineRegs) (hs : MdpMergeSavedRegs rb0 a prevBuf r1)
    (hsp : r2.sp = rb0.sp - 0xcf0#64 := by rfl) (hx19 : r2.x19 = r1.x19 := by rfl)
    (hx20 : r2.x20 = r1.x20 := by rfl) (hx21 : r2.x21 = r1.x21 := by rfl)
    (hx23 : r2.x23 = r1.x23 := by rfl) (hx24 : r2.x24 = r1.x24 := by rfl)
    (hx25 : r2.x25 = r1.x25 := by rfl) (hx26 : r2.x26 = r1.x26 := by rfl)
    (hx27 : r2.x27 = r1.x27 := by rfl) (hx28 : r2.x28 = r1.x28 := by rfl)
    (hx29 : r2.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64 := by rfl)
    (h10 : r2.simd.v10 = r1.simd.v10 := by rfl) (h11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r2.simd.v12 = r1.simd.v12 := by rfl) (h13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r2.simd.v14 = r1.simd.v14 := by rfl) (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    MdpMergeSavedRegs rb0 a prevBuf r2 :=
  ⟨hsp, hx19.trans hs.2.1, hx20.trans hs.2.2.1, hx21.trans hs.2.2.2.1,
   hx23.trans hs.2.2.2.2.1, hx24.trans hs.2.2.2.2.2.1, hx25.trans hs.2.2.2.2.2.2.1,
   hx26.trans hs.2.2.2.2.2.2.2.1, hx27.trans hs.2.2.2.2.2.2.2.2.1,
   hx28.trans hs.2.2.2.2.2.2.2.2.2.1, hx29,
   simdV10To15Eq_upd hs.2.2.2.2.2.2.2.2.2.2.2 h10 h11 h12 h13 h14 h15⟩

theorem mdpMergeSavedRegs_call {rb0 : MachineRegs} {a : MdpArgs} {prevBuf : BitVec 64}
    {rPre rCall rPost : MachineRegs} (hs : MdpMergeSavedRegs rb0 a prevBuf rPre)
    (hcs : CalleeSavedPreserved rCall rPost)
    (hsp : rCall.sp = rb0.sp - 0xcf0#64 := by rfl) (hx19 : rCall.x19 = rPre.x19 := by rfl)
    (hx20 : rCall.x20 = rPre.x20 := by rfl) (hx21 : rCall.x21 = rPre.x21 := by rfl)
    (hx23 : rCall.x23 = rPre.x23 := by rfl) (hx24 : rCall.x24 = rPre.x24 := by rfl)
    (hx25 : rCall.x25 = rPre.x25 := by rfl) (hx26 : rCall.x26 = rPre.x26 := by rfl)
    (hx27 : rCall.x27 = rPre.x27 := by rfl) (hx28 : rCall.x28 = rPre.x28 := by rfl)
    (hx29 : rCall.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64 := by rfl)
    (h10 : rCall.simd.v10 = rPre.simd.v10 := by rfl) (h11 : rCall.simd.v11 = rPre.simd.v11 := by rfl)
    (h12 : rCall.simd.v12 = rPre.simd.v12 := by rfl) (h13 : rCall.simd.v13 = rPre.simd.v13 := by rfl)
    (h14 : rCall.simd.v14 = rPre.simd.v14 := by rfl) (h15 : rCall.simd.v15 = rPre.simd.v15 := by rfl) :
    MdpMergeSavedRegs rb0 a prevBuf rPost :=
  ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans (hx19.trans hs.2.1),
   hcs.x20_eq.trans (hx20.trans hs.2.2.1), hcs.x21_eq.trans (hx21.trans hs.2.2.2.1),
   hcs.x23_eq.trans (hx23.trans hs.2.2.2.2.1), hcs.x24_eq.trans (hx24.trans hs.2.2.2.2.2.1),
   hcs.x25_eq.trans (hx25.trans hs.2.2.2.2.2.2.1), hcs.x26_eq.trans (hx26.trans hs.2.2.2.2.2.2.2.1),
   hcs.x27_eq.trans (hx27.trans hs.2.2.2.2.2.2.2.2.1), hcs.x28_eq.trans (hx28.trans hs.2.2.2.2.2.2.2.2.2.1),
   hcs.x29_eq.trans hx29,
   simdV10To15Eq_step hs.2.2.2.2.2.2.2.2.2.2.2 hcs h10 h11 h12 h13 h14 h15⟩

set_option maxHeartbeats 400000 in
/-- Steps `+0x2154..+0x21a0` inside `mdpPrevMergeCoreAtom` (`startOff = 0x20fc`), decoding a
1-byte protobuf tag `tagByte` (`< 128`) and dispatching through `messageDecryptPrekeyJtAtom[idx]`
to `0x20fc + targetLocalOff`. -/
theorem mdp_step_tag_from_2154 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs)
    (tagByte : BitVec 8) (tagVal wireVal : BitVec 64) (idx targetLocalOff : Nat)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (afterTag : List (BitVec 8))
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (htag_lt : tagByte.toNat < 128) (htag_ze : tagByte.zeroExtend 64 = tagVal)
    (hwire_eq : tagVal &&& 7#64 = wireVal) (hwire_lt : wireVal < 6#64)
    (hfn_nz : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) ≠ 0#32)
    (hidx_eq : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) - 1#32).zeroExtend 64 =
      BitVec.ofNat 64 idx)
    (hidx_le : idx ≤ 14)
    (hjt_pc : ∀ jtStart : BitVec 64,
      (jtStart + 0xa8#64) + ((messageDecryptPrekeyJtAtom.bytes.getD idx 0#8).zeroExtend 64 <<< 2) =
        jtStart + BitVec.ofNat 64 targetLocalOff)
    (hlen62 : (tagByte :: afterTag).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ rJt : MachineRegs,
      MdpMergeSavedRegs rb0 a prevBuf rJt →
      rJt.x0 = wireVal → rJt.x22 = tagVal →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + BitVec.ofNat 64 (0x20fc + targetLocalOff))
        (ctx ∗ regsOwn rJt ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
            (curPtr + 1#64) afterTag ∗
          ptsTo (curPtr + 1#64) dq afterTag ∗
          m.Heap pa sa ∗ (ptsTo curPtr dq [tagByte] ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2154#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) curPtr (tagByte :: afterTag) ∗
        ptsTo curPtr dq (tagByte :: afterTag) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
  refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc 0x58 hpl hctx mdpPrevMergeCoreAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub; have _ := hven mdpPrevMergeCoreAtom.id 0x5c
  refine reaches_with_mdp_jt_sub hctx idx hidx_le (AtomSep.sepConj_elim_right _ _) ?_
  intro plSub
  have hsp_r := hs.1; have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with sp := spF, x29 := spF + 0xc90#64 } := by
    cases r; dsimp [spF] at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [spF]
  sym_steps
  rw [show ((rb0.sp - 0xcf0#64) + 0xc90#64) - 152#64 = (rb0.sp - 0xcf0#64) + 0xbf8#64 by bv_omega]
  have hd_tag : CryptoVerification.LibsignalProtoCodec.decodeVarint (tagByte :: afterTag) =
      some (tagVal, afterTag) := by rw [← htag_ze]; exact decodeVarint_tag_byte htag_lt afterTag
  have hlen_c0 : afterTag.length + 1 < 2 ^ 64 := by simp at hlen62; omega
  have hcall_tag := liftMdpAtomOk mdpPrevMergeCoreAtom 0x20fc
    (handshake_decode_varint_some_ok m ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) curPtr dq
      (tagByte :: afterTag) afterTag tagVal pa sa hpl hctx hwire
      (hslow ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) curPtr .full dq (tagByte :: afterTag) pa sa))
  sym_call hcall_tag
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›
  have hs1 := mdpMergeSavedRegs_call hs hcs1
  sym_open_inv as ⟨hx0_1, hx1_1⟩
  rw [show afterTag.length + 1 - afterTag.length = 1 by omega, show BitVec.ofNat 64 1 = 1#64 from rfl]
  have hsplit1 : ptsTo curPtr dq (tagByte :: afterTag) =
      (ptsTo curPtr dq [tagByte] ∗ ptsTo (curPtr + 1#64) dq afterTag) := by
    simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tagByte]) (bs2 := afterTag) (by simp; omega)
  rw [hsplit1, hx0_1, hx1_1]
  have hhi32 : tagVal >>> 32 = 0#64 := by
    rw [← htag_ze]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth_of_le (by decide)]
    change tagByte.toNat / 2 ^ 32 = 0; omega
  sym_steps; sym_branch hb1
  · exfalso; revert hb1
    simp [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, hhi32]
  · sym_steps; sym_branch hb2
    · exfalso
      have hge : 6#64 ≤ wireVal := by simpa [hwire_eq] using hb2
      have : ¬ (6#64 ≤ wireVal) := by bv_omega
      exact this hge
    · have hsw : ∀ v : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 v) = v :=
        fun v => BitVec.eq_of_toNat_eq (by simp)
      sym_steps; sym_branch hb3
      · exfalso
        simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
          hsw, beq_iff_eq] at hb3
        exact hfn_nz hb3
      · sym_steps 1
        simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte, hsw]
        rw [show BitVec.truncate 32 1#64 = 1#32 from rfl, hidx_eq]
        sym_steps 1; sym_branch hb4
        · exfalso
          have hgt14 : 14#32 < BitVec.truncate 32 (BitVec.ofNat 64 idx) := by simpa using hb4
          rw [BitVec.lt_def, show (14#32 : BitVec 32).toNat = 14 from rfl,
            BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)] at hgt14
          omega
        · sym_steps to 0xa4
          sym_step
          let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpPrevMergeCoreAtom.id 0x20fc
          rw [hjt_pc (plSub.atomAddr mdpPrevMergeCoreAtom.id)]
          sym_bind_regs rJt
          refine reaches_exit_sub pl ctx (BitVec.ofNat 64 (0x20fc + targetLocalOff))
            (hpc := by
              dsimp only [plSub]
              rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]
              exact congrArg (pl.atomAddr messageDecryptPrekeyClosureAtom.id + ·)
                (BitVec.ofNat_add 0x20fc targetLocalOff).symm) ?_
          have hsJt : MdpMergeSavedRegs rb0 a prevBuf rJt :=
            ⟨rfl, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
             hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
             hs.2.2.2.2.2.2.2.2.2.1, rfl, simdV10To15Eq_upd hs1.2.2.2.2.2.2.2.2.2.2.2⟩
          refine Reaches.mono_pre (by sep_frame)
            (hk rJt hsJt (by dsimp [rJt]; exact hwire_eq) rfl)

/-- Steps `+0x2148..+0x2154` (checking `afterTag.length + 1 ≠ 0`) and invokes `mdp_step_tag_from_2154`. -/
theorem mdp_step_tag_from_2148 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs)
    (tagByte : BitVec 8) (tagVal wireVal : BitVec 64) (idx targetLocalOff : Nat)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (afterTag : List (BitVec 8))
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (htag_lt : tagByte.toNat < 128) (htag_ze : tagByte.zeroExtend 64 = tagVal)
    (hwire_eq : tagVal &&& 7#64 = wireVal) (hwire_lt : wireVal < 6#64)
    (hfn_nz : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) ≠ 0#32)
    (hidx_eq : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) - 1#32).zeroExtend 64 =
      BitVec.ofNat 64 idx)
    (hidx_le : idx ≤ 14)
    (hjt_pc : ∀ jtStart : BitVec 64,
      (jtStart + 0xa8#64) + ((messageDecryptPrekeyJtAtom.bytes.getD idx 0#8).zeroExtend 64 <<< 2) =
        jtStart + BitVec.ofNat 64 targetLocalOff)
    (hlen62 : (tagByte :: afterTag).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ rJt : MachineRegs,
      MdpMergeSavedRegs rb0 a prevBuf rJt →
      rJt.x0 = wireVal → rJt.x22 = tagVal →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + BitVec.ofNat 64 (0x20fc + targetLocalOff))
        (ctx ∗ regsOwn rJt ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
            (curPtr + 1#64) afterTag ∗
          ptsTo (curPtr + 1#64) dq afterTag ∗
          m.Heap pa sa ∗ (ptsTo curPtr dq [tagByte] ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) curPtr (tagByte :: afterTag) ∗
        ptsTo curPtr dq (tagByte :: afterTag) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_bd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
  refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc 0x4c hpl hctx mdpPrevMergeCoreAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hsp_r := hs.1; have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with sp := spF, x29 := spF + 0xc90#64 } := by
    cases r; dsimp [spF] at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 3
  sym_branch hcbz
  · exfalso
    have h0 := (ofNat64_eq_zero_iff (by simp at hlen62 ⊢; omega)).mp hcbz
    simp at h0
  · sym_bind_regs r54
    refine reaches_exit_sub pl ctx 0x2154#64 ?_
    have hpack_c :
        (ptsToU64 ((rb0.sp - 0xcf0#64) + 0xbf8#64) .full ((rb0.sp - 0xcf0#64) + 0x930#64) ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x930#64) .full curPtr ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x938#64) .full (BitVec.ofNat 64 (tagByte :: afterTag).length)) ⊢
        CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) curPtr (tagByte :: afterTag) := by
      unfold CliProstBufCursorOwn
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
    sep_rw [hpack_c]
    exact Reaches.mono_pre (by sep_frame)
      (mdp_step_tag_from_2154 m pops a tagByte tagVal wireVal idx targetLocalOff
        prevBuf curPtr dq afterTag rem pa sa rb0 r54 Frame post
        hsp0 hf_le hrem htag_lt htag_ze hwire_eq hwire_lt hfn_nz hidx_eq hidx_le hjt_pc
        hlen62 hp72 hs72 hpl hctx hwire hslow (mdpMergeSavedRegs_upd r54 hs) hk)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a
