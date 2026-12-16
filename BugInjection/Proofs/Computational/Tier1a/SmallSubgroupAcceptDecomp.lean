/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import GeneratedLean.ProtocolAtoms
public import BugInjection.Proofs.Computational.Tier1a.VDecCompact

/-!
# Canonical VDec Decompilation for `smallSubgroupAccept` (`SmallSubgroupAcceptDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `smallSubgroupAccept`, using canonical `AtomId`
`⟨"tier1a_canon", 101⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol
open BugInjection.Proofs.Computational.Tier1a.VDecCompact

def savedSlots_0 := savedCalleeSlots 0 [.x29, .x30, .x28, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80))] ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27)] ++ savedSlots_0)
def symLocs_2 : List (Loc × SymVal) :=
  ([(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80))] ++ savedSlots_0)

def smallSubgroupAcceptHints : FnHints :=
  { layout := {
      frameSize := 4944,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .alloca 0 8 4856, .slot 0 4864 8, .slot 1 4872 8, .slot
        2 4880 8, .pad 4888 8, .slot 3 4896 8, .slot 4 4904 8, .slot 5 4912 8, .slot
        6 4920 8, .slot 7 4928 8, .slot 8 4936 8] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [8, 0]),
      mkBIn (-4944) symLocs_0 (g64 [0, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [23, 20, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [23, 20, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [20, 22, 24, 23, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 21, 20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [21, 22, 20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 23, 20, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [23, 22, 20, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [20, 22, 24, 23, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 21, 20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [21, 22, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [24, 23, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [8, 24, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [24, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [8, 23, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [23, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [24, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [23, 9, 19, 8, 20]),
      mkBIn (-4944) symLocs_1 (g64 [20, 1]),
      mkBIn (-4944) symLocs_0 (g64 [22, 23, 20, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [23, 22, 21, 20, 24, 19]),
      mkBIn (-4944) symLocs_0 (g64 [20, 22, 24, 23, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [21, 19, 20, 22]),
      mkBIn (-4944) symLocs_0 (g64 [22, 21, 19, 20]),
      mkBIn (-4944) symLocs_0 (g64 [21, 22, 20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 23, 20, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [23, 22, 20, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [20, 22, 24, 23, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 21, 19, 20]),
      mkBIn (-4944) symLocs_0 (g64 [21, 19, 20, 22]),
      mkBIn (-4944) symLocs_0 (g64 [8, 10, 19, 21, 20, 22]),
      mkBIn (-4944) symLocs_0 (g64 [10, 21, 19, 23, 20, 22]),
      mkBIn (-4944) symLocs_0 (g64 [21, 9, 23, 19, 22, 20]),
      mkBIn (-4944) symLocs_0 (g64 [21, 23, 22, 20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 0, 20, 19]),
      mkBIn (-4944) symLocs_2 (g64 [0, 20, 22, 19, 21]),
      mkBIn (-4944) ([(.gpr 0#5, .entrySp (-1744)), (.gpr 1#5, .entrySp (-4912)), (.gpr 2#5, .entrySp (-176)), (.gpr 23#5, .entrySp (-4912)), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27)] ++ savedSlots_0) [(.vreg 1#5, .v128), (.vreg 2#5, .v128), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)],
      mkBIn (-4944) ([(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27)] ++ savedSlots_0) [(.vreg 2#5, .v128), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)],
      mkBIn (-4944) symLocs_1 (g64 [20, 21]),
      mkBIn (-4944) symLocs_1 (g64 [19, 8, 20]),
      mkBIn (-4944) symLocs_1 (g64 [19, 8, 20]),
      mkBIn (-4944) symLocs_1 (g64 [9, 10, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [9, 19, 8, 20]),
      mkBIn (-4944) symLocs_1 (g64 [19, 9, 8, 20]),
      mkBIn (-4944) symLocs_1 [],
      mkBIn (-4944) symLocs_0 (g64 [23, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 23, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 23, 24, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 23, 24, 21, 19]),
      mkBIn (-4944) symLocs_2 (g64 [0, 22, 19]),
      mkBIn (-4944) [] [],
      mkBIn (-4944) [] []
    ],
    retRegs := [] }

def smallSubgroupAcceptAtomId : AtomId := ⟨"tier1a_canon", 101⟩

def smallSubgroupAcceptBlocks : List CompactBlock := [
  { words := [
        0xa9bb7bfd#32, 0xf9000bfc#32, 0xa9025ff8#32, 0xa90357f6#32,
        0xa9044ff4#32, 0x910003fd#32, 0xd14007ff#32, 0xf90003ff#32,
        0xd10c03ff#32, 0xaa0003f5#32, 0xaa0803f3#32, 0x94000000#32,
        0x52801800#32, 0x52800021#32, 0x94000000#32, 0xb4002ce0#32
      ] },
  { words := [
        0x6f07e7e0#32, 0x52801808#32, 0xaa0003f4#32, 0xa90083e8#32,
        0x52800408#32, 0x910202a1#32, 0xf9000fe8#32, 0x910083e8#32,
        0xad000000#32, 0x910182a0#32, 0x94000000#32, 0xa94263e8#32,
        0xf9401bf7#32, 0xf100051f#32, 0x54000640#32
      ] },
  { words := [
        0xf10286ff#32, 0x54002562#32
      ] },
  { words := [
        0x52800416#32, 0xb4000197#32
      ] },
  { words := [
        0x8b160280#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32,
        0x8b1702d6#32, 0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32,
        0xf9000ff6#32, 0x94000000#32, 0x14000002#32
      ] },
  { words := [
        0xf9000ff6#32
      ], hasTerm := false },
  { words := [
        0x910083e8#32, 0x910082a0#32, 0x910282a1#32, 0x94000000#32,
        0xa94263e8#32, 0xf9401bf7#32, 0xf100051f#32, 0x54000340#32
      ] },
  { words := [
        0xf94007e8#32, 0xcb160108#32, 0xeb0802ff#32, 0x54002328#32
      ] },
  { words := [
        0xb4000197#32
      ] },
  { words := [
        0x8b160280#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32,
        0x8b1702d6#32, 0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32,
        0xf9000ff6#32, 0x94000000#32, 0x14000002#32
      ] },
  { words := [
        0xf9000ff6#32
      ], hasTerm := false },
  { words := [
        0x910083e8#32, 0x910182a0#32, 0x910282a1#32, 0x94000000#32,
        0xa94263e8#32, 0xf9401bf7#32, 0xf100051f#32, 0x54000561#32
      ] },
  { words := [
        0x12001f08#32, 0x7100051f#32, 0x540000cc#32
      ] },
  { words := [
        0x35000188#32
      ] },
  { words := [
        0x92401f17#32, 0xb2410fe8#32, 0xaa1703e9#32, 0x14000012#32
      ] },
  { words := [
        0x7100091f#32, 0x54000161#32
      ] },
  { words := [
        0xd2800108#32, 0x9278dee9#32, 0xf2f00008#32, 0xb2400108#32,
        0x1400000b#32
      ] },
  { words := [
        0xd2800108#32, 0xaa1f03e9#32, 0xd348ff17#32, 0xf2f00008#32,
        0x14000006#32
      ] },
  { words := [
        0xd2800108#32, 0xaa1f03f7#32, 0xaa1f03e9#32, 0xf2f00008#32,
        0xb27f0108#32
      ], hasTerm := false },
  { words := [
        0x92401eea#32, 0xaa0a0129#32, 0xa900a668#32, 0xf94007e1#32,
        0x52800028#32, 0xb9000268#32, 0xb4001a81#32
      ] },
  { words := [
        0xaa1403e0#32, 0x52800022#32, 0x914007ff#32, 0x910c03ff#32,
        0xa9444ff4#32, 0xf9400bfc#32, 0xa94357f6#32, 0xa9425ff8#32,
        0xa8c57bfd#32, 0x14000000#32
      ] },
  { words := [
        0xf94007e8#32, 0xcb160108#32, 0xeb0802ff#32, 0x54001bc8#32
      ] },
  { words := [
        0xb40001f7#32
      ] },
  { words := [
        0x8b160280#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32,
        0x8b1702d6#32, 0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32,
        0xf9000ff6#32, 0x94000000#32, 0x3943a2a8#32, 0x7100051f#32,
        0x540000c0#32
      ] },
  { words := [
        0x1400001d#32
      ] },
  { words := [
        0xf9000ff6#32, 0x3943a2a8#32, 0x7100051f#32, 0x54000321#32
      ] },
  { words := [
        0x910083e8#32, 0x910426a0#32, 0x910282a1#32, 0x94000000#32,
        0xa942dff8#32, 0xb94023e8#32, 0x3707f728#32
      ] },
  { words := [
        0xf94007e8#32, 0xcb160108#32, 0xeb0802ff#32, 0x54001908#32
      ] },
  { words := [
        0xb4000197#32
      ] },
  { words := [
        0x8b160280#32, 0xaa1803e1#32, 0xaa1703e2#32, 0x94000000#32,
        0x8b1702d6#32, 0xaa1803e0#32, 0xaa1703e1#32, 0x52800022#32,
        0xf9000ff6#32, 0x94000000#32, 0x14000002#32
      ] },
  { words := [
        0xf9000ff6#32
      ], hasTerm := false },
  { words := [
        0xf94072a8#32, 0xf940050a#32, 0xb400112a#32
      ] },
  { words := [
        0xf9400117#32, 0x394002e8#32, 0xf100211f#32, 0x540010e1#32
      ] },
  { words := [
        0xd2800109#32, 0xf118855f#32, 0xf2f00009#32, 0x540010a1#32
      ] },
  { words := [
        0xf9406ea8#32, 0xf131811f#32, 0x540010a1#32
      ] },
  { words := [
        0xf9406aa1#32, 0x52818be2#32, 0x38401428#32, 0x390083e8#32,
        0x910083e8#32, 0xb2400100#32, 0x94000000#32, 0x394006e8#32,
        0x91000ae1#32, 0x5280c3e2#32, 0x393203e8#32, 0x913203e8#32,
        0xb2400100#32, 0x94000000#32, 0xd10183a8#32, 0x910083e0#32,
        0x913203e1#32, 0x94000000#32, 0x94000000#32, 0x52800400#32,
        0x52800021#32, 0x94000000#32, 0xb4001580#32
      ] },
  { words := [
        0xf94007f5#32, 0x910083f7#32, 0x3dc4a2e0#32, 0x3dc4a6e1#32,
        0xcb1602a8#32, 0xf1007d1f#32, 0xad000400#32, 0x540012c9#32
      ] },
  { words := [
        0xad400001#32, 0x8b160288#32, 0x910082d6#32, 0x52800401#32,
        0x52800022#32, 0xad000101#32, 0xf9000ff6#32, 0x94000000#32,
        0x6f00e400#32, 0x910083e0#32, 0xaa1f03e1#32, 0xaa1403e3#32,
        0xaa1603e4#32, 0x3d84b6e0#32, 0x3d84b2e0#32, 0x3d84aee0#32,
        0x3d84aae0#32, 0x3d84a6e0#32, 0x3d84a2e0#32, 0x94000000#32,
        0xad4386e0#32, 0x90000008#32, 0x91000108#32, 0x913203f6#32,
        0x528005c9#32, 0x913203e0#32, 0x910083e1#32, 0xd10183a2#32,
        0x3d832ee0#32, 0xad448ae0#32, 0x3d8332e1#32, 0x52800c03#32,
        0x910102d8#32, 0xa90227e8#32, 0x3d8336e0#32, 0xad4287e0#32,
        0x3d833ae2#32, 0x3dc013e2#32, 0x3d831ee0#32
      ], hasTerm := false },
  { words := [
        0x3d8322e1#32, 0xad4387e0#32, 0x3d831ae2#32, 0x3d8326e0#32,
        0x3d832ae1#32, 0x94000000#32, 0x6f00e400#32, 0xad0103e0#32,
        0xad0203e0#32, 0x3dc00be0#32, 0x3dc00fe1#32, 0x3dc013e2#32,
        0x3dc017e3#32, 0x3d8326e3#32, 0x3d8322e2#32, 0x3d831ee1#32,
        0x3d831ae0#32, 0xb900667f#32, 0x3dc4aae2#32, 0x3dc4aee3#32,
        0x3dc4b2e4#32, 0x3dc4a6e0#32, 0x3dc4a2e1#32, 0xb900027f#32,
        0xad020fe2#32, 0x3dc4b6e2#32, 0xad0103e1#32, 0xad030be4#32,
        0x3dc013e2#32, 0x3d831ee0#32, 0x3d831ae1#32
      ], hasTerm := false },
  { words := [
        0xad4287e0#32, 0x3d832ae2#32, 0x3d832ee0#32, 0x3dc01fe0#32,
        0x3d8322e1#32, 0x3d8326e0#32, 0x3dc322e0#32, 0x3dc326e1#32,
        0x3c824260#32, 0x3dc32ae0#32, 0x3c834261#32, 0x3dc32ee1#32,
        0x3c844260#32, 0x3dc31ae0#32, 0x3c854261#32, 0x3dc31ee1#32,
        0x3c804260#32, 0x3c814261#32, 0xb40002b5#32
      ] },
  { words := [
        0xaa1403e0#32, 0xaa1503e1#32, 0x52800022#32, 0x94000000#32,
        0x14000010#32
      ] },
  { words := [
        0xb2410fe9#32, 0x14000007#32
      ] },
  { words := [
        0xb24117e9#32, 0x14000005#32
      ] },
  { words := [
        0x91006929#32, 0xaa0a03e8#32, 0x14000002#32
      ] },
  { words := [
        0x91006529#32
      ], hasTerm := false },
  { words := [
        0xa900a269#32, 0x5280c408#32, 0xf9000e68#32, 0xf94007e1#32,
        0x52800028#32, 0xb9000268#32, 0xb5ffe5c1#32
      ] },
  { words := [
        0x914007ff#32, 0x910c03ff#32, 0xa9444ff4#32, 0xf9400bfc#32,
        0xa94357f6#32, 0xa9425ff8#32, 0xa8c57bfd#32, 0xd65f03c0#32
      ] },
  { words := [
        0x910023e0#32, 0x52800401#32, 0xaa1703e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa9415bf4#32, 0x17fffed1#32
      ] },
  { words := [
        0x910023e0#32, 0xaa1603e1#32, 0xaa1703e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa9415bf4#32, 0x17fffee2#32
      ] },
  { words := [
        0x910023e0#32, 0xaa1603e1#32, 0xaa1703e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa9415bf4#32, 0x17ffff1d#32
      ] },
  { words := [
        0x910023e0#32, 0xaa1603e1#32, 0xaa1703e2#32, 0x52800023#32,
        0x52800024#32, 0x94000000#32, 0xa9415bf4#32, 0x17ffff33#32
      ] },
  { words := [
        0xaa0003f4#32, 0x910023e0#32, 0xaa1603e1#32, 0x52800402#32,
        0x52800023#32, 0x52800024#32, 0x94000000#32, 0xaa1403e0#32,
        0xa9415bf4#32, 0xf94007f5#32, 0x17ffff61#32
      ] },
  { words := [], hasTerm := false, isUnreachable := true },
  { gap := [
        0x52800020#32, 0x52801801#32, 0x94000000#32
      ], words := [], hasTerm := false, isUnreachable := true }
]

abbrev smallSubgroupAcceptSymSigs : List (TargetRef × Nat × Nat) :=
  [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1),
    (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym
    "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0,
    0), (.sym
    "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
    false, 2, 0), (.sym
    "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false,
    2, 0), (.sym "memcpy" false, 3, 1), (.atom
    rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
    0, 5, 0), (.atom
    rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
    0, 4, 1), (.atom
    rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
    0, 5, 1), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, 0, 0)]

def smallSubgroupAcceptCompact : CompactFn :=
  { atomId := smallSubgroupAcceptAtomId
    symSigs := smallSubgroupAcceptSymSigs
    sretSyms := [3, 4]
    relocs := [
      { offset := 0x2c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x38, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x68, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x98, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0xb0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0xfc, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x114, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x12c, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x1e4, kind := .jump26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x208, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x220, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x250, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x280, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x298, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x2f4, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x310, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x320, kind := .call26, target := .sym
          "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate"
          false, addend := 0 },
      { offset := 0x324, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x330, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x374, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x3a4, kind := .call26, target := .atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x3ac, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 },
      { offset := 0x3b0, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 },
      { offset := 0x408, kind := .call26, target := .atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x4c8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x540, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x560, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x580, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5a0, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5c4, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5e0, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x5ec, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" false, addend := 0
          }
    ]
    blocks := smallSubgroupAcceptBlocks
    tail := [
      0x52800020#32, 0x52800401#32, 0x94000000#32
    ]
    hints := smallSubgroupAcceptHints }

def smallSubgroupAccept_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 760) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .store .X64 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0xc0#32) [],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 0 [1, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 52 [] 1 [0, 7, 5] }

def smallSubgroupAccept_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const128 0xffffffffffffffffffffffffffffffff#128) [],  -- %3
      .pure (.const32 0xc0#32) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure .zext32to64 [3],  -- %8
      .storePair64 1 0 8,  -- effect
      .pure (.const32 0x20#32) [],  -- %9
      .pure (.const64 0x80#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .pure (.allocaAddr 0 16) [],  -- %12
      .pure .zext32to64 [3],  -- %13
      .store .X64 1 0,  -- effect
      .storePairQ 13 10 10,  -- effect
      .pure (.const64 0x60#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .pure (.allocaAddr 0 24) [],  -- %16
      .call 3 [0, 1, 5] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %17
      .loadPair64 0,  -- %18..%19
      .pure (.allocaAddr 0 40) [],  -- %20
      .load .X64 false true 0,  -- %21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .sub64 [4, 0],  -- %23
      .pure .subFlags64 [5, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 12 [5, 3, 22, 18] 2 [3, 18, 5, 23, 22] }

def smallSubgroupAccept_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xa1#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1]  -- %7
    ],
    term := .condBr (.flags .CS 0) 47 [7, 5, 4, 3] 3 [7, 6, 5, 4, 3] }

def smallSubgroupAccept_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x20#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .zext32to64 [1]  -- %7
    ],
    term := .condBr (.eqZero64 7) 5 [1, 4, 6, 3] 4 [6, 0, 5, 7, 4, 3] }

def smallSubgroupAccept_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 5 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0  -- call (void)
    ],
    term := .jump 6 [15, 7, 19, 14] }

def smallSubgroupAccept_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 3 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 12 [5, 3, 13, 14] 7 [15, 3, 14, 5, 16, 13] }

def smallSubgroupAccept_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 48 [10, 9, 7, 6, 5] 8 [9, 10, 8, 7, 6, 5] }

def smallSubgroupAccept_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 10 [4, 1, 3, 0] 9 [3, 4, 2, 5, 1, 0] }

def smallSubgroupAccept_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 5 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0  -- call (void)
    ],
    term := .jump 11 [15, 7, 19, 14] }

def smallSubgroupAccept_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 3 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .NE 0) 21 [15, 3, 14, 5, 16, 13] 12 [5, 3, 13, 14] }

def smallSubgroupAccept_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 49 [10, 9, 7, 6, 5] 22 [9, 10, 6, 8, 7, 5] }

def smallSubgroupAccept_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 25 [4, 3, 0, 2] 23 [2, 4, 1, 5, 3, 0] }

def smallSubgroupAccept_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 5 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0,  -- call (void)
      .pure (.const64 0xe8#64) [],  -- %20
      .pure .add64 [16, 0],  -- %21
      .load .B8 false false 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 26 [21, 13, 25, 20] 24 [21, 20, 25, 13] }

def smallSubgroupAccept_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 31 [3, 2, 1, 0] }

def smallSubgroupAccept_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xe0#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .X64 false true 0  -- %9
    ],
    term := .condBr (.eqZero64 0) 41 [8, 3, 7] 32 [3, 0, 8, 9, 7, 6] }

def smallSubgroupAccept_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 5,  -- %6
      .load .B8 false false 0,  -- %7
      .pure .zext32to64 [0],  -- %8
      .pure (.const64 0x8#64) [],  -- %9
      .pure .sub64 [1, 0],  -- %10
      .pure .subFlags64 [2, 1],  -- %11
      .pure .zext32to64 [4]  -- %12
    ],
    term := .condBr (.flags .NE 1) 42 [10, 0, 8] 33 [11, 9, 10, 6, 8, 7] }

def smallSubgroupAccept_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %6
      .pure (.const64 0x621#64) [],  -- %7
      .pure .sub64 [7, 0],  -- %8
      .pure .subFlags64 [8, 1],  -- %9
      .pure (.const64 0xffffffffffff#64) [],  -- %10
      .pure .and64 [4, 0],  -- %11
      .pure (.const64 0x8000000000000000#64) [],  -- %12
      .pure .or64 [1, 0]  -- %13
    ],
    term := .condBr (.flags .NE 4) 43 [0, 13, 11, 9] 34 [12, 0, 10, 11, 8, 9] }

def smallSubgroupAccept_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd8#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0xc60#64) [],  -- %9
      .pure .sub64 [1, 0],  -- %10
      .pure .subFlags64 [2, 1]  -- %11
    ],
    term := .condBr (.flags .NE 0) 44 [10, 8, 3, 6] 35 [11, 9, 7, 6, 8] }

def smallSubgroupAccept_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd0#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0xc5f#32) [],  -- %8
      .pure (.const64 0x1#64) [],  -- %9
      .pure .add64 [2, 0],  -- %10
      .load .B8 false false 3,  -- %11
      .pure (.allocaAddr 0 24) [],  -- %12
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .or64 [1, 0],  -- %15
      .pure .zext32to64 [7],  -- %16
      .call 5 [1, 6, 0] 1,  -- %17
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [17, 0],  -- %19
      .load .B8 false false 0,  -- %20
      .pure (.const64 0x2#64) [],  -- %21
      .pure .add64 [20, 0],  -- %22
      .pure (.const32 0x61f#32) [],  -- %23
      .pure (.allocaAddr 0 3192) [],  -- %24
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 3192) [],  -- %25
      .pure (.const64 0x1#64) [],  -- %26
      .pure .or64 [1, 0],  -- %27
      .pure .zext32to64 [4],  -- %28
      .call 5 [1, 6, 0] 1,  -- %29
      .pure (.allocaAddr 0 4760) [],  -- %30
      .pure (.allocaAddr 0 24) [],  -- %31
      .pure (.allocaAddr 0 3192) [],  -- %32
      .call 4 [2, 1, 0] 0,  -- call (void)
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %33
      .pure (.const32 0x1#32) [],  -- %34
      .pure .zext32to64 [1],  -- %35
      .pure .zext32to64 [1],  -- %36
      .call 0 [1, 0] 1  -- %37
    ],
    term := .condBr (.eqZero64 0) 53 [] 36 [35, 0, 34, 33] }

def smallSubgroupAccept_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 24) [],  -- %6
      .pure (.const64 0x1280#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 24) [],  -- %10
      .pure (.const64 0x1290#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .loadQ 0,  -- %13
      .pure .sub64 [8, 13],  -- %14
      .pure (.const64 0x1f#64) [],  -- %15
      .pure .sub64 [1, 0],  -- %16
      .pure .subFlags64 [2, 1],  -- %17
      .storePairQ 16 8 4  -- effect
    ],
    term := .condBr (.flags .LS 0) 51 [16, 17, 14] 37 [16, 15, 17, 14, 12] }

def smallSubgroupAccept_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .loadPairQ 4,  -- %5..%6
      .pure .add64 [5, 4],  -- %7
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [6, 0],  -- %9
      .pure (.const32 0x20#32) [],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .storePairQ 4 6 5,  -- effect
      .pure (.allocaAddr 0 16) [],  -- %12
      .store .X64 0 3,  -- effect
      .pure .zext32to64 [2],  -- %13
      .pure .zext32to64 [2],  -- %14
      .call 1 [14, 1, 0] 0,  -- call (void)
      .pure (.const128 0x0#128) [],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [1, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 18],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 12],  -- %22
      .pure (.allocaAddr 0 24) [],  -- %23
      .pure (.const64 0x12d0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %26
      .pure (.const64 0x12c0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %29
      .pure (.const64 0x12b0#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %32
      .pure (.const64 0x12a0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 19,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %35
      .pure (.const64 0x1290#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .storeQ 0 22,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %38
      .pure (.const64 0x1280#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .storeQ 0 25,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %41
      .undef64,  -- %42
      .call 8 [1, 24, 0, 22, 20] 1,  -- %43
      .pure (.allocaAddr 0 24) [],  -- %44
      .pure (.const64 0x70#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .loadPairQ 0,  -- %47..%48
      .pure (.symAddr 9 0) [],  -- %49
      .pure (.const32 0x2e#32) [],  -- %50
      .pure (.allocaAddr 0 24) [],  -- %51
      .pure (.const64 0xcb0#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %54
      .pure (.const64 0x90#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .loadPairQ 0,  -- %57..%58
      .pure (.allocaAddr 0 24) [],  -- %59
      .pure (.const64 0xcc0#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .storeQ 0 13,  -- effect
      .pure (.const32 0x60#32) [],  -- %62
      .pure (.allocaAddr 0 24) [],  -- %63
      .pure .zext32to64 [13],  -- %64
      .storePair64 1 15 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %65
      .pure (.const64 0xcd0#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 72) [],  -- %68
      .loadPairQ 0,  -- %69..%70
      .pure (.allocaAddr 0 24) [],  -- %71
      .pure (.const64 0xce0#64) [],  -- %72
      .pure .add64 [1, 0],  -- %73
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %74
      .loadQ 0,  -- %75
      .pure (.allocaAddr 0 24) [],  -- %76
      .pure (.const64 0xc70#64) [],  -- %77
      .pure .add64 [1, 0],  -- %78
      .storeQ 0 9,  -- effect
      .pure .zext32to64 [16]  -- %79
    ],
    term := .jump 38 [9, 4, 0, 76, 75, 78] }

def smallSubgroupAccept_ir_38 : BasicBlock :=
  { params := [.v128, .v128, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 24) [],  -- %6
      .pure (.const64 0xc80#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 104) [],  -- %9
      .loadPairQ 0,  -- %10..%11
      .pure (.allocaAddr 0 24) [],  -- %12
      .pure (.const64 0xc60#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %15
      .pure (.const64 0xc90#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %18
      .pure (.const64 0xca0#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 3192) [],  -- %21
      .pure (.allocaAddr 0 24) [],  -- %22
      .pure (.allocaAddr 0 4760) [],  -- %23
      .call 7 [2, 1, 0, 21] 1,  -- %24
      .pure (.const128 0x0#128) [],  -- %25
      .pure (.allocaAddr 0 24) [],  -- %26
      .storePairQ 0 1 1,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %27
      .storePairQ 0 2 2,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %28
      .loadQ 0,  -- %29
      .pure (.allocaAddr 0 40) [],  -- %30
      .loadQ 0,  -- %31
      .pure (.allocaAddr 0 56) [],  -- %32
      .loadQ 0,  -- %33
      .pure (.allocaAddr 0 72) [],  -- %34
      .loadQ 0,  -- %35
      .pure (.allocaAddr 0 24) [],  -- %36
      .pure (.const64 0xc90#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 3,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %39
      .pure (.const64 0xc80#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %42
      .pure (.const64 0xc70#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %45
      .pure (.const64 0xc60#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 18,  -- effect
      .pure (.const64 0x64#64) [],  -- %48
      .pure .add64 [45, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %51
      .pure (.const64 0x12a0#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .loadQ 0,  -- %54
      .pure (.allocaAddr 0 24) [],  -- %55
      .pure (.const64 0x12b0#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .loadQ 0,  -- %58
      .pure (.allocaAddr 0 24) [],  -- %59
      .pure (.const64 0x12c0#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .loadQ 0,  -- %62
      .pure (.allocaAddr 0 24) [],  -- %63
      .pure (.const64 0x1290#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .loadQ 0,  -- %66
      .pure (.allocaAddr 0 24) [],  -- %67
      .pure (.const64 0x1280#64) [],  -- %68
      .pure .add64 [1, 0],  -- %69
      .loadQ 0,  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .store .W32 68 0,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %72
      .storePairQ 0 18 14,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %73
      .pure (.const64 0x12d0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .loadQ 0,  -- %76
      .pure (.allocaAddr 0 24) [],  -- %77
      .storePairQ 0 7 11,  -- effect
      .pure (.allocaAddr 0 88) [],  -- %78
      .storePairQ 0 16 2,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %79
      .loadQ 0,  -- %80
      .pure (.allocaAddr 0 24) [],  -- %81
      .pure (.const64 0xc70#64) [],  -- %82
      .pure .add64 [1, 0],  -- %83
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %84
      .pure (.const64 0xc60#64) [],  -- %85
      .pure .add64 [1, 0],  -- %86
      .storeQ 0 16  -- effect
    ],
    term := .jump 39 [6, 83, 82, 81] }

def smallSubgroupAccept_ir_39 : BasicBlock :=
  { params := [.v128, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 72) [],  -- %4
      .loadPairQ 0,  -- %5..%6
      .pure (.allocaAddr 0 24) [],  -- %7
      .pure (.const64 0xca0#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %10
      .pure (.const64 0xcb0#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 104) [],  -- %13
      .loadQ 0,  -- %14
      .pure (.allocaAddr 0 24) [],  -- %15
      .pure (.const64 0xc80#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %18
      .pure (.const64 0xc90#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %21
      .pure (.const64 0xc80#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 24) [],  -- %25
      .pure (.const64 0xc90#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .loadQ 0,  -- %28
      .pure (.const64 0x24#64) [],  -- %29
      .pure .add64 [28, 0],  -- %30
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %31
      .pure (.const64 0xca0#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .loadQ 0,  -- %34
      .pure (.const64 0x34#64) [],  -- %35
      .pure .add64 [34, 0],  -- %36
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %37
      .pure (.const64 0xcb0#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .loadQ 0,  -- %40
      .pure (.const64 0x44#64) [],  -- %41
      .pure .add64 [40, 0],  -- %42
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %43
      .pure (.const64 0xc60#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .loadQ 0,  -- %46
      .pure (.const64 0x54#64) [],  -- %47
      .pure .add64 [46, 0],  -- %48
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %49
      .pure (.const64 0xc70#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .loadQ 0,  -- %52
      .pure (.const64 0x4#64) [],  -- %53
      .pure .add64 [52, 0],  -- %54
      .storeQ 0 8,  -- effect
      .pure (.const64 0x14#64) [],  -- %55
      .pure .add64 [54, 0],  -- %56
      .storeQ 0 4  -- effect
    ],
    term := .condBr (.eqZero64 54) 46 [] 40 [53, 54] }

def smallSubgroupAccept_ir_40 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 46 [] }

def smallSubgroupAccept_ir_46 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def smallSubgroupAcceptIrOverrides : List (Nat × BasicBlock) :=
  [(0, smallSubgroupAccept_ir_0), (1, smallSubgroupAccept_ir_1), (2, smallSubgroupAccept_ir_2), (3, smallSubgroupAccept_ir_3), (4, smallSubgroupAccept_ir_4), (6, smallSubgroupAccept_ir_6), (7, smallSubgroupAccept_ir_7), (8, smallSubgroupAccept_ir_8), (9, smallSubgroupAccept_ir_9), (11, smallSubgroupAccept_ir_11), (21, smallSubgroupAccept_ir_21), (22, smallSubgroupAccept_ir_22), (23, smallSubgroupAccept_ir_23), (24, smallSubgroupAccept_ir_24), (31, smallSubgroupAccept_ir_31), (32, smallSubgroupAccept_ir_32), (33, smallSubgroupAccept_ir_33), (34, smallSubgroupAccept_ir_34), (35, smallSubgroupAccept_ir_35), (36, smallSubgroupAccept_ir_36), (37, smallSubgroupAccept_ir_37), (38, smallSubgroupAccept_ir_38), (39, smallSubgroupAccept_ir_39), (40, smallSubgroupAccept_ir_40), (46, smallSubgroupAccept_ir_46)]

def smallSubgroupAcceptAtom : CodeAtom := smallSubgroupAcceptCompact.atom
def smallSubgroupAcceptMachCFG : FnMachCFG := smallSubgroupAcceptCompact.machCFG
def smallSubgroupAcceptIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64]
    retTys := [], allocas := [4856]
    blocks := smallSubgroupAcceptCompact.irBlocks smallSubgroupAcceptIrOverrides }

private theorem smallSubgroupAccept_meta_ok :
    checkFnCertMeta smallSubgroupAcceptAtom smallSubgroupAcceptMachCFG smallSubgroupAcceptHints smallSubgroupAcceptIR
      smallSubgroupAcceptCompact.chunks smallSubgroupAcceptCompact.tailBytes smallSubgroupAcceptCompact.blockOffs = true := by
  decide +kernel

private theorem smallSubgroupAccept_mach_c0 :
    (((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).drop 0).take 16).all
      smallSubgroupAcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem smallSubgroupAccept_lift_c0 :
    ((((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).zipIdx 0).drop 0).take 16).all
      (smallSubgroupAcceptCompact.checkLiftEntryDirect smallSubgroupAcceptCompact.blockOffs smallSubgroupAcceptIrOverrides) = true := by
  decide +kernel
private theorem smallSubgroupAccept_mach_c1 :
    (((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).drop 16).take 16).all
      smallSubgroupAcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem smallSubgroupAccept_lift_c1 :
    ((((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).zipIdx 0).drop 16).take 16).all
      (smallSubgroupAcceptCompact.checkLiftEntryDirect smallSubgroupAcceptCompact.blockOffs smallSubgroupAcceptIrOverrides) = true := by
  decide +kernel
private theorem smallSubgroupAccept_mach_c2 :
    (((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).drop 32).take 16).all
      smallSubgroupAcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem smallSubgroupAccept_lift_c2 :
    ((((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).zipIdx 0).drop 32).take 16).all
      (smallSubgroupAcceptCompact.checkLiftEntryDirect smallSubgroupAcceptCompact.blockOffs smallSubgroupAcceptIrOverrides) = true := by
  decide +kernel
private theorem smallSubgroupAccept_mach_c3 :
    (((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).drop 48).take 16).all
      smallSubgroupAcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem smallSubgroupAccept_lift_c3 :
    ((((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).zipIdx 0).drop 48).take 16).all
      (smallSubgroupAcceptCompact.checkLiftEntryDirect smallSubgroupAcceptCompact.blockOffs smallSubgroupAcceptIrOverrides) = true := by
  decide +kernel

theorem smallSubgroupAccept_decompiled :
    checkFnDecompiled smallSubgroupAcceptAtom smallSubgroupAcceptMachCFG smallSubgroupAcceptHints smallSubgroupAcceptIR = true := by
  refine smallSubgroupAcceptCompact.checkFnDecompiled_ok_direct smallSubgroupAcceptIR smallSubgroupAcceptIrOverrides rfl smallSubgroupAccept_meta_ok (by decide) ?_ ?_ (by decide)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact smallSubgroupAccept_mach_c0
    | 1 => exact smallSubgroupAccept_mach_c1
    | 2 => exact smallSubgroupAccept_mach_c2
    | 3 => exact smallSubgroupAccept_mach_c3
    | _ + 4 =>
      have hlen : (smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).length ≤ 64 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact smallSubgroupAccept_lift_c0
    | 1 => exact smallSubgroupAccept_lift_c1
    | 2 => exact smallSubgroupAccept_lift_c2
    | 3 => exact smallSubgroupAccept_lift_c3
    | _ + 4 =>
      have hlen : ((smallSubgroupAcceptCompact.blockOffs.zip smallSubgroupAcceptCompact.blocks).zipIdx 0).length ≤ 64 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem smallSubgroupAccept_all64 : smallSubgroupAcceptHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp
