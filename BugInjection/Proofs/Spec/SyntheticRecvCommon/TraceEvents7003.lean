/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean
public import Init.Data.String
public import BugInjection.Framework.CliSatisfiable
public import BugInjection.Proofs.Spec.Common.CompFitsPin
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CompI7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003KyberLits
public import BugInjection.Mutants.Synthetic.Bug12.Witness
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import Symbolic.Proofs.Swarm.CREF.Sem
public import Symbolic.Proofs.Swarm.UA.ClassicalBridge

/-!
# Concrete Trace Events, Fast Byte Constants, and Wire Evaluations for Seed 7003

Defines the structured CLI events and fast (`leBytes`) byte constants for both round-4 receive-path
synthetic mutant witnesses (`DecryptCloneNotPersistedCli` and `SignalMsgCanonicalMacCli`), proves
exact trace equality with the generated witness modules, and discharges concrete wire-parsing facts
via `decide +kernel`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003

open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement (WireFields)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open Symbolic.BugInjection
open Symbolic.BugInjection.Synthetic.Witnesses
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberLits
  (compKyber7003Pk compKyber7003Ct0)

/-! ## 1. Common Setup & Fast Hex Conversion Infrastructure -/

abbrev setup7003 : PQXDHSpqrSetup := DecryptCloneNotPersistedCli.setup

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

theorem hexBytes_ofList (cs : List Char) :
    hexBytes (String.ofList cs) = hexBytes.go hexDigit cs := by
  unfold hexBytes hexDigit
  rw [String.toList_ofList]

private theorem raw_eq_of_go {raw fast : HwBytes} {s : String} {cs : List Char}
    (h1 : raw = hexBytes s) (h2 : s = String.ofList cs)
    (h3 : hexBytes.go hexDigit cs = fast) : raw = fast := by
  rw [h1, h2, hexBytes_ofList, h3]

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex7003" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let sLit ← Lean.Meta.whnf eWhnf.getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex7003" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  Lean.Meta.whnf eWhnf.getAppArgs[0]!

/-! ## 2. Raw Witness Event Projections & Trace Equalities -/

def peerAddrBob : CryptoVerification.SignalSession.Address :=
  ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩

def peerAddrAlice : CryptoVerification.SignalSession.Address :=
  ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩

def bun0Raw : HwBytes :=
  match DecryptCloneNotPersistedCli.trace with
  | .run ev :: _ => ev.input
  | _ => []

def coins0Raw : HwBytes :=
  match DecryptCloneNotPersistedCli.trace with
  | .run ev :: _ => ev.coins
  | _ => []

def out0Raw : HwBytes :=
  match DecryptCloneNotPersistedCli.trace with
  | .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

def pt1M1Raw : HwBytes :=
  match DecryptCloneNotPersistedCli.trace with
  | _ :: .run ev :: _ => ev.input
  | _ => []

def coins1Raw : HwBytes :=
  match DecryptCloneNotPersistedCli.trace with
  | _ :: .run ev :: _ => ev.coins
  | _ => []

def out1M1Raw : HwBytes :=
  match DecryptCloneNotPersistedCli.trace with
  | _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

def coins2Raw : HwBytes :=
  match DecryptCloneNotPersistedCli.trace with
  | _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

def coins3M1Raw : HwBytes :=
  match DecryptCloneNotPersistedCli.trace with
  | [_, _, _, .run ev] => ev.coins
  | _ => []

def pt1M2Raw : HwBytes :=
  match SignalMsgCanonicalMacCli.trace with
  | _ :: .run ev :: _ => ev.input
  | _ => []

def out1M2Raw : HwBytes :=
  match SignalMsgCanonicalMacCli.trace with
  | _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

def pt3M2Raw : HwBytes :=
  match SignalMsgCanonicalMacCli.trace with
  | [_, _, _, .run ev, _] => ev.input
  | _ => []

def coins3M2Raw : HwBytes :=
  match SignalMsgCanonicalMacCli.trace with
  | [_, _, _, .run ev, _] => ev.coins
  | _ => []

def out3M2Raw : HwBytes :=
  match SignalMsgCanonicalMacCli.trace with
  | [_, _, _, .run ev, _] => match ev.exit with | some (_, b) => b | none => []
  | _ => []

def in4M2Raw : HwBytes :=
  match SignalMsgCanonicalMacCli.trace with
  | [_, _, _, _, .run ev] => ev.input
  | _ => []

def coins4M2Raw : HwBytes :=
  match SignalMsgCanonicalMacCli.trace with
  | [_, _, _, _, .run ev] => ev.coins
  | _ => []

def ev0 : RunEvent :=
  { party := "alice", cmd := .init peerAddrBob "bundle",
    input := bun0Raw, coins := coins0Raw, exit := some (0, out0Raw) }

def ev1_m1 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt1M1Raw, coins := coins1Raw, exit := some (0, out1M1Raw) }

def ev2_m1 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out1M1Raw, coins := coins2Raw, exit := some (0, pt1M1Raw) }

def ev3_m1 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out1M1Raw, coins := coins3M1Raw, exit := some (0, pt1M1Raw) }

def ev1_m2 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt1M2Raw, coins := coins1Raw, exit := some (0, out1M2Raw) }

def ev2_m2 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out1M2Raw, coins := coins2Raw, exit := some (0, pt1M2Raw) }

def ev3_m2 : RunEvent :=
  { party := "bob", cmd := .send peerAddrAlice,
    input := pt3M2Raw, coins := coins3M2Raw, exit := some (0, out3M2Raw) }

def ev4_m2 : RunEvent :=
  { party := "alice", cmd := .recv peerAddrBob,
    input := in4M2Raw, coins := coins4M2Raw, exit := some (0, pt3M2Raw) }

def m1Events : List CliEvent := [.run ev0, .run ev1_m1, .run ev2_m1, .run ev3_m1]
def m2Events : List CliEvent := [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2, .run ev4_m2]

theorem m1Events_eq : m1Events = DecryptCloneNotPersistedCli.trace := rfl
theorem m2Events_eq : m2Events = SignalMsgCanonicalMacCli.trace := rfl

/-! ## 3. Protocol Crypto & Wire Sub-Constants -/

def ek0Bytes : HwBytes :=
  leBytes 32 0xd9bc7510b3d2d6a1804dab877fca3b18417756446631596e8a4c403ab71b6d4c

def ent0Bytes : HwBytes :=
  leBytes 32 0x493fc11c53fd9e2aa8539b7c455004296f2598a04dd1863e84edf648f38bf19c

def dhsA0Bytes : HwBytes :=
  leBytes 32 0x2bc4eeb6128b7f6d083f5ab6e2ffd1eaae0b7aeb811e7784d651c787ec1822ca

def kyberCt0Bytes : HwBytes := compKyber7003Ct0

def kyberSs0Bytes : HwBytes :=
  leBytes 32 0x59920ad96193931f3d01f1adc28ba6110b3342ded884eb9323999ce16e0e85d8

def rk0Bytes : HwBytes :=
  leBytes 32 0x5be241056f0a0d329c6f6581b1778631a7c9d74f96cc88387c695805845ecd08

def ck0Bytes : HwBytes :=
  leBytes 32 0x3b06cb3133113b84f1e0be49f227edd6d4182852ff8555446ce25c958282bb22

def pqrBytes : HwBytes :=
  leBytes 32 0xb46d2bdd11b558d5e91c43c08f4bfececa40c8fdf71358789adac0d1f7271a88

def rk1Bytes : HwBytes :=
  leBytes 32 0xf3bb7c4a02b30500396dd37feb194a199a61cc5ce8d859c51a9eee4984f2c19e

def cksA0Bytes : HwBytes :=
  leBytes 32 0x430eee9bc333cc3996374a42ba60b6c04b320d829c73019b01bbc2a9e6ba7761

def cksA1Bytes : HwBytes :=
  leBytes 32 0x5bc19e6c86137447d64a35e5259929754dce722abb1353435ece70da8cd2da7b

def seedA0Bytes : HwBytes :=
  leBytes 32 0x80ff64ba4f241ac36f1bcc690d25e5bd8f43d2281e9e3c4994f92821d3d3c64b

def salt1Bytes : HwBytes :=
  leBytes 32 0x730a5aa2cc08006ff3eb1eb9dcf77c1983a9d8e511f5c9f761dc95d435380322

def encKey1Bytes : HwBytes :=
  leBytes 32 0x75cda8f74f0dca433bd25ed143a8d794963f2524af10b01874d23214baf6f10d

def macKey1Bytes : HwBytes :=
  leBytes 32 0x22f78ca921b1b815175c8dd13bf0a2fbb8a193b0f948f09187d95861ff010d62

def iv1Bytes : HwBytes := leBytes 16 0xddd85e8a03dfc0ed9bf161bf977fe90b

def pqMsg1Bytes : HwBytes :=
  leBytes 32 0xf151c808705bc8f868b0b9c9e67ff3b643a7097764ed6f2d27782f0001010101 ++
  leBytes 5 0xc20f0e0a6d

def addr1Bytes : HwBytes :=
  leBytes 32 0xc3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a00 ++
  leBytes 4 0x1f6e5d4

def wire1Prefix7003 : HwBytes :=
  leBytes 28 0x7b43185e2b9537442e866cbb05f716eb3c69e9038c94c31d05210a44 ++
  leBytes 14 0x2022001800105f76647da8f9eff3

def wire1Suffix7003 : HwBytes :=
  leBytes 28 0xc8f868b0b9c9e67ff3b643a7097764ed6f2d27782f0001010101252a ++
  leBytes 28 0x4f3e2d1c0b9a5f4e4d3b2e1c6f8a002432c20f0e0a6df151c808705b ++
  leBytes 21 0x1f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a

def ct1M1Bytes : HwBytes :=
  leBytes 32 0x77fcacd933fb2da2d0df911b453d5c189821af6a2bcc1e7cd2594e9fba553a03

def wire1M1Bytes : HwBytes := wire1Prefix7003 ++ ct1M1Bytes ++ wire1Suffix7003
def mac1M1Bytes : HwBytes := leBytes 8 0x77faff36ebc36f83
def msg1M1Bytes : HwBytes := wire1M1Bytes ++ mac1M1Bytes

def ct1M2Bytes : HwBytes :=
  leBytes 32 0x9f2c2254ffda392774931baccae040a31930f1ff1a4808a728152518cef704c7

def wire1M2Bytes : HwBytes := wire1Prefix7003 ++ ct1M2Bytes ++ wire1Suffix7003
def mac1M2Bytes : HwBytes := leBytes 8 0xb3d2d3d3d90ece82
def msg1M2Bytes : HwBytes := wire1M2Bytes ++ mac1M2Bytes

def rk2Bytes : HwBytes :=
  leBytes 32 0x8aa867412882726e3513187ea03e33f950728e186f91ae3e5e943bd43090c70e

def cksB0Bytes : HwBytes :=
  leBytes 32 0xc23df73db5841eae70619b6b208d7b2f478218cfc97069fa7cd4f6d4f2053866

def cksB1Bytes : HwBytes :=
  leBytes 32 0x0be90377dc56518fc8d6f8e5645f7ae83ff8ecffd37e5ccaba4365ae1411780e

def seedB0Bytes : HwBytes :=
  leBytes 32 0x488a8593c1e259c9e2a80beebc0532cc00cf04132e8d18a97489611988d6d9fe

def salt3Bytes : HwBytes :=
  leBytes 32 0x8629792bc15c60339e9bae1fe878062eec9e1b5741fa20aa884c7ecd92619983

def encKey3Bytes : HwBytes :=
  leBytes 32 0x6b3a160c55b1505bae804da2eabf33e8b0aa8097987a4cfada3841c07e2ec632

def macKey3Bytes : HwBytes :=
  leBytes 32 0x9f1d83f1d3a30c3e0729ec99c1828889a0aff56910016e47103fd911f370ff15

def iv3Bytes : HwBytes := leBytes 16 0x3c47d809ee2dd6c7df0f65cd9f87a88e
def pqMsg3Bytes : HwBytes := leBytes 4 0x00010101

def ct3M2Bytes : HwBytes :=
  leBytes 32 0xa39246265b8ed09def86b4b169bba133a71d50fd0854ebe96550c97b26b68dd8

def wire3Tail7003 : HwBytes :=
  leBytes 28 0x2bd43f40d71f98ea8e78c6aff64bac6e587f231e78128fb95805210a ++
  leBytes 28 0x1d50fd0854ebe96550c97b26b68dd82022001800101cd39fadc08505 ++
  leBytes 23 0x10101042aa39246265b8ed09def86b4b169bba133a7

def wire3M2Bytes : HwBytes := leBytes 1 0x44 ++ wire3Tail7003
def mac3M2Bytes : HwBytes := leBytes 8 0x5cf306cd3f2d0f62
def body3M2Bytes : HwBytes := wire3M2Bytes ++ mac3M2Bytes

def ivBlock1Bytes : HwBytes :=
  leBytes 32 0xb619121ef7a2db8e33011113d6fe381bddd85e8a03dfc0ed9bf161bf977fe90b

def ivBlock3Bytes : HwBytes :=
  leBytes 32 0xe1dca467fa64a4df62976748e1f3ad053c47d809ee2dd6c7df0f65cd9f87a88e

def wire4M2Bytes : HwBytes := leBytes 5 0x1782a104f ++ wire3Tail7003
def body4M2Bytes : HwBytes := wire4M2Bytes ++ mac3M2Bytes

def infoPqxdhBytes : HwBytes :=
  leBytes 32 0x54535952435f3635322d4148535f3931353532585f7478655472657073696857 ++
  leBytes 14 0x343230312d524542594b2d534c41

def infoRatchetBytes : HwBytes := leBytes 14 0x7465686374615272657073696857
def infoMessageKeysBytes : HwBytes := leBytes 18 0x7379654b6567617373654d72657073696857

/-! ## 4. Fast `leBytes` Event Constants & Raw-to-Fast Bridges -/

def bun0Prefix7003 : HwBytes :=
  leBytes 28 0x8ae ++
  leBytes 28 0x7eb2c4fb8e7d6043a905000000070000000000000000000000000000 ++
  leBytes 28 0x5c5dea8a137fb2de762f64d0b08d8e5a2c0abbfe09c8485bbe6bf0d ++
  leBytes 28 0xeddff3d3ba0e6eb2d11ed7e4604ea967f1ebb4550b6ce2651e53c94b ++
  leBytes 28 0xc42c7b9bec09619bcc35d6b963b3fe0ab8a3c7d7a72f2cfc041be0e6 ++
  leBytes 8 0x8000000098303d1

def bun0Suffix7003 : HwBytes :=
  leBytes 28 0xd3f256dc13b80696ed45bd6f8a53c23338bd6230b22ffc6ae16ec840 ++
  leBytes 28 0x16c7bfaf711c9f79fee1b10ed6da870244a9dead09ab129924e194d2 ++
  leBytes 28 0x6b0595cef2ba17dcb76b9bfdfcbbe5e3f0a46f058b13c481302802f4 ++
  leBytes 13 0x39db4be71a22438b40690e5457

def bun0Bytes : HwBytes := bun0Prefix7003 ++ compKyber7003Pk ++ bun0Suffix7003

theorem bun0Raw_eq : bun0Raw = bun0Bytes :=
  raw_eq_of_go (s := str_of_hex7003 bun0Raw) (cs := chars_of_hex7003 bun0Raw) rfl rfl
    (by decide +kernel)

def coins0Bytes : HwBytes :=
  ek0Bytes ++
  leBytes 32 0xbba93a8425f42eed597e6ff646a22848836336f352f6f18babd8caf1ce076e9c ++
  leBytes 32 0x7b63c96f035dba254a8368984d1f01a0af78144d2d60a1d195506e86f58fbb3e ++
  leBytes 32 0x26d6dba8c3bc43531885d79b1e8fd97c2bd42d454f61f050c87a40044754bd29 ++
  leBytes 32 0x379145498dbf403ffbf678c16b4c891c6373d553e77259fd5969c99e9681362a ++
  dhsA0Bytes

theorem coins0Raw_eq : coins0Raw = coins0Bytes :=
  raw_eq_of_go (s := str_of_hex7003 coins0Raw) (cs := chars_of_hex7003 coins0Raw) rfl rfl
    (by decide +kernel)

def out0Bytes : HwBytes := []

theorem out0Raw_eq : out0Raw = out0Bytes :=
  raw_eq_of_go (s := str_of_hex7003 out0Raw) (cs := chars_of_hex7003 out0Raw) rfl rfl
    (by decide +kernel)

def pt1M1Bytes : HwBytes := leBytes 20 0x726566736e6172742d657269772d79616c706572

theorem pt1M1Raw_eq : pt1M1Raw = pt1M1Bytes :=
  raw_eq_of_go (s := str_of_hex7003 pt1M1Raw) (cs := chars_of_hex7003 pt1M1Raw) rfl rfl
    (by decide +kernel)

def coins1Bytes : HwBytes :=
  leBytes 32 0x6be40bda2bd67b154bd869ad12aadb8565893e89ca71434be5c973e76b027184 ++
  leBytes 32 0xde171f78824832651eaacd4181e5662919e731755ea86ab5f6e44b5649b36896

theorem coins1Raw_eq : coins1Raw = coins1Bytes :=
  raw_eq_of_go (s := str_of_hex7003 coins1Raw) (cs := chars_of_hex7003 coins1Raw) rfl rfl
    (by decide +kernel)

def out1Prefix7003 : HwBytes :=
  leBytes 28 0x8762756784ce34df71893c8f43045b330e89b246e2d7940521124403 ++
  leBytes 28 0x277d75d5b9b32678f590412e87ce65405211a4191d00ca5dd02c28c ++
  leBytes 19 0x19f226f70c3a23cdfd99e2f2fcd891a46c9b6

def out1Mid7003 : HwBytes := leBytes 11 0x80ca1420938073008d728

def out1M1Bytes : HwBytes := out1Prefix7003 ++ msg1M1Bytes ++ out1Mid7003 ++ kyberCt0Bytes

theorem out1M1Raw_eq : out1M1Raw = out1M1Bytes :=
  raw_eq_of_go (s := str_of_hex7003 out1M1Raw) (cs := chars_of_hex7003 out1M1Raw) rfl rfl
    (by decide +kernel)

def coins2Bytes : HwBytes :=
  leBytes 32 0x6ed24d47021506af37bdb42f9be02955f166a99eb814489f19354db373c86270

theorem coins2Raw_eq : coins2Raw = coins2Bytes :=
  raw_eq_of_go (s := str_of_hex7003 coins2Raw) (cs := chars_of_hex7003 coins2Raw) rfl rfl
    (by decide +kernel)

def coins3M1Bytes : HwBytes :=
  leBytes 32 0x29d9f938fcf0ffc541c95556f4a4f76b8240f422c45bf97ae9c9fecab9253c68

theorem coins3M1Raw_eq : coins3M1Raw = coins3M1Bytes :=
  raw_eq_of_go (s := str_of_hex7003 coins3M1Raw) (cs := chars_of_hex7003 coins3M1Raw) rfl rfl
    (by decide +kernel)

def pt1M2Bytes : HwBytes := leBytes 17 0x6e6f69737365732d6873696c6261747365

theorem pt1M2Raw_eq : pt1M2Raw = pt1M2Bytes :=
  raw_eq_of_go (s := str_of_hex7003 pt1M2Raw) (cs := chars_of_hex7003 pt1M2Raw) rfl rfl
    (by decide +kernel)

def out1M2Bytes : HwBytes := out1Prefix7003 ++ msg1M2Bytes ++ out1Mid7003 ++ kyberCt0Bytes

theorem out1M2Raw_eq : out1M2Raw = out1M2Bytes :=
  raw_eq_of_go (s := str_of_hex7003 out1M2Raw) (cs := chars_of_hex7003 out1M2Raw) rfl rfl
    (by decide +kernel)

def pt3M2Bytes : HwBytes := leBytes 19 0x796c7065722d646574616369746e6568747561

theorem pt3M2Raw_eq : pt3M2Raw = pt3M2Bytes :=
  raw_eq_of_go (s := str_of_hex7003 pt3M2Raw) (cs := chars_of_hex7003 pt3M2Raw) rfl rfl
    (by decide +kernel)

def coins3M2Bytes : HwBytes :=
  coins3M1Bytes ++
  leBytes 32 0x5bda890c5f5fa0760d9cde0faa6977e0c62b976079e9deb19a0b39d140c26815

theorem coins3M2Raw_eq : coins3M2Raw = coins3M2Bytes :=
  raw_eq_of_go (s := str_of_hex7003 coins3M2Raw) (cs := chars_of_hex7003 coins3M2Raw) rfl rfl
    (by decide +kernel)

def out3M2Bytes : HwBytes := wireWhisperTag :: body3M2Bytes

theorem out3M2Raw_eq : out3M2Raw = out3M2Bytes :=
  raw_eq_of_go (s := str_of_hex7003 out3M2Raw) (cs := chars_of_hex7003 out3M2Raw) rfl rfl
    (by decide +kernel)

def in4M2Bytes : HwBytes := wireWhisperTag :: body4M2Bytes

theorem in4M2Raw_eq : in4M2Raw = in4M2Bytes :=
  raw_eq_of_go (s := str_of_hex7003 in4M2Raw) (cs := chars_of_hex7003 in4M2Raw) rfl rfl
    (by decide +kernel)

def coins4M2Bytes : HwBytes :=
  leBytes 32 0x911a74b930f8ffed7ffa796f019a35a6bd93dffe566f2333fdb08281e36eaaa7

theorem coins4M2Raw_eq : coins4M2Raw = coins4M2Bytes :=
  raw_eq_of_go (s := str_of_hex7003 coins4M2Raw) (cs := chars_of_hex7003 coins4M2Raw) rfl rfl
    (by decide +kernel)

/-! ## 5. Kernel-Checked Concrete Wire Facts -/

def checkPreKey7003 (w : HwBytes) (msg wire mac ct pq : HwBytes) : Bool :=
  match parsePreKeyWire w with
  | some p =>
    decide (p.version = 4) &&
    decide (p.preKeyId = none) &&
    decide (p.signedPreKeyId = 7) &&
    decide (p.kyberPreKeyId = some 9) &&
    decide (p.kyberCiphertext = some (kyberKey kyberCt0Bytes)) &&
    decide (p.baseKey = ecKey (compPubOfIdx 3)) &&
    decide (p.baseKey.take 33 = ecKey (compPubOfIdx 3)) &&
    decide (p.identityKey = ecKey (compPubOfIdx 0)) &&
    decide (p.identityKey.take 33 = ecKey (compPubOfIdx 0)) &&
    decide (p.message = msg) &&
    decide (msg.take (msg.length - 8) = wire) &&
    decide (msg.drop (msg.length - 8) = mac) &&
    decide (p.inner.ciphertext = ct) &&
    decide (p.inner.senderRatchetKey.bytes.toList = compPubOfIdx 4) &&
    decide (p.inner.counter = 0) &&
    decide (p.inner.previousCounter = 0) &&
    decide (p.inner.messageVersion = 4) &&
    decide (p.inner.pqRatchet = pq) &&
    decide (preKeySpqrIndex p = 1)
  | none => false

theorem checkPreKey7003_m1 :
    checkPreKey7003 out1M1Bytes msg1M1Bytes wire1M1Bytes mac1M1Bytes ct1M1Bytes pqMsg1Bytes =
      true := by
  decide +kernel

theorem checkPreKey7003_m2 :
    checkPreKey7003 out1M2Bytes msg1M2Bytes wire1M2Bytes mac1M2Bytes ct1M2Bytes pqMsg1Bytes =
      true := by
  decide +kernel

theorem out1M2_preKeyWire_eq :
    out1M2Bytes = preKeyWire none 7 9 1111 (ecKey (compPubOfIdx 0))
      (compPubOfIdx 3) kyberCt0Bytes msg1M2Bytes := by
  decide +kernel

theorem out3M2_split_eq :
    out3M2Bytes = wireWhisperTag :: body3M2Bytes ∧
    body3M2Bytes = wire3M2Bytes ++ mac3M2Bytes ∧
    body3M2Bytes.take (body3M2Bytes.length - 8) = wire3M2Bytes ∧
    body3M2Bytes.drop (body3M2Bytes.length - 8) = mac3M2Bytes ∧
    wire3M2Bytes.length = 80 ∧
    mac3M2Bytes.length = 8 := by
  decide +kernel

theorem in4M2_split_eq :
    in4M2Bytes = wireWhisperTag :: body4M2Bytes ∧
    body4M2Bytes = wire4M2Bytes ++ mac3M2Bytes ∧
    body4M2Bytes.take (body4M2Bytes.length - 8) = wire4M2Bytes ∧
    body4M2Bytes.drop (body4M2Bytes.length - 8) = mac3M2Bytes ∧
    wire4M2Bytes.length = 84 ∧
    parsePreKeyWire in4M2Bytes = none := by
  decide +kernel

def checkWhisper4M2 : Bool :=
  match CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec body4M2Bytes with
  | .ok m =>
    decide (m.ciphertext = ct3M2Bytes) &&
    decide (m.senderRatchetKey.bytes.toList = compPubOfIdx 5) &&
    decide (m.pqRatchet = pqMsg3Bytes) &&
    decide (m.counter = 0) &&
    decide (m.previousCounter = 0) &&
    decide (m.messageVersion = 4)
  | .error _ => false

theorem checkWhisper4M2_eq : checkWhisper4M2 = true := by
  decide +kernel

def ev4Variation : DY.TrWire.EncodingVariation :=
  { versionLowNibble := 15
    ratchetKeyTrailingBytes := []
    counterHigh := 0
    previousCounterHigh := 0
    fields := [.extra 2 (.varint 42) 0 0, .extra 15 (.varint 1) 0 0,
      .known 1 0 0, .known 2 0 0, .known 3 0 0, .known 4 0 0, .known 5 0 0] }

theorem trWireBytes_ev4Variation_eq :
    DY.Libsignal.Composed.Refinement.trWireBytes [] ev4Variation
      (WireFields.ofBytes [4#8] (compPubOfIdx 5) [0, 0, 0, 0] [0, 0, 0, 0] ct3M2Bytes)
      pqMsg3Bytes = wire4M2Bytes := by
  decide +kernel

theorem trWireBytes_m2_1_eq :
    DY.Libsignal.Composed.Refinement.trWireBytes addr1Bytes DY.TrWire.canonicalVariation
      (WireFields.ofBytes [4#8] (compPubOfIdx 4) [0, 0, 0, 0] [0, 0, 0, 0] ct1M2Bytes)
      pqMsg1Bytes = wire1M2Bytes := by
  decide +kernel

theorem trWireBytes_m2_3_eq :
    DY.Libsignal.Composed.Refinement.trWireBytes [] DY.TrWire.canonicalVariation
      (WireFields.ofBytes [4#8] (compPubOfIdx 5) [0, 0, 0, 0] [0, 0, 0, 0] ct3M2Bytes)
      pqMsg3Bytes = wire3M2Bytes := by
  decide +kernel

theorem addr1_eq_serialized :
    addr1Bytes = serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ := by
  decide +kernel

theorem bun0_props :
    bun0Bytes.length = DY.Libsignal.PQXDH.Refinement.preKeyBundleByteLength ∧
    bun0Bytes[4]? = some 0#8 ∧
    bundlePreKeyIds bun0Bytes = (none, 7#32, 9#32) ∧
    slice bun0Bytes 46 33 = ecKey (compPubOfIdx 2) ∧
    slice bun0Bytes 79 64 = setup7003.spkSig ∧
    slice bun0Bytes 147 1569 = kyberKey setup7003.kyberPk ∧
    slice bun0Bytes 1716 64 = setup7003.kyberPkSig ∧
    slice bun0Bytes 1780 33 = ecKey (compPubOfIdx 1) := by
  decide +kernel

theorem ofByteArray_info_labels :
    ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 = infoPqxdhBytes ∧
    ofByteArray "WhisperRatchet".toUTF8 = infoRatchetBytes ∧
    ofByteArray "WhisperMessageKeys".toUTF8 = infoMessageKeysBytes := by
  simp only [String.toUTF8_eq_toByteArray]
  decide

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
