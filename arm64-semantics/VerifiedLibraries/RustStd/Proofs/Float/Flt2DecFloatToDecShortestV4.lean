/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
public import VerifiedLibraries.RustStd.Generated.Float.Flt2DecFloatToDecShortestV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.FloatV4

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

@[expose] def floatToDecShortest_liveAtom : CodeAtom :=
  rINvNtNtCs2kXltWtc1W_4core3fmt5float32float_to_decimal_common_shortestdEB6Atom

@[expose] def floatToDecShortest_callees : List Arm64AtomCalleeDesc :=
  [{ sym := 0,
     target := AtomSep.ObjLink.TargetRef.sym
                 "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_opt"
                 false,
     addend := 0,
     ccId := 53,
     stackNeed := 112,
     flavor := AtomSep.AbiFlavor.sysv },
   { sym := 1,
     target := AtomSep.ObjLink.TargetRef.sym
                 "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortest"
                 false,
     addend := 0,
     ccId := 53,
     stackNeed := 1712,
     flavor := AtomSep.AbiFlavor.sysv },
   { sym := 2,
     target := AtomSep.ObjLink.TargetRef.sym "_RNvNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec17digits_to_dec_str" false,
     addend := 0,
     ccId := 32,
     stackNeed := 16,
     flavor := AtomSep.AbiFlavor.sysv },
   { sym := 3,
     target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 21 } 0,
     addend := 0,
     ccId := 11,
     stackNeed := 256,
     flavor := AtomSep.AbiFlavor.sysv }]

@[expose] def floatToDecShortest_dataRefs : List Arm64DataRefDesc :=
  [{ sym := 4, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 80 } 0, addend := 0, symAddend := 0 },
   { sym := 5, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 81 } 0, addend := 0, symAddend := 0 },
   { sym := 6, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 82 } 0, addend := 0, symAddend := 0 },
   { sym := 7, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 83 } 0, addend := 0, symAddend := 0 },
   { sym := 8, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 84 } 0, addend := 0, symAddend := 0 },
   { sym := 9, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 85 } 0, addend := 0, symAddend := 0 }]

@[expose] def floatToDecShortest_chunks : List FrameChunk :=
  [ProofLib.Arm64.V4.FrameChunk.localAlloca 0 192,
   ProofLib.Arm64.V4.FrameChunk.saved,
   ProofLib.Arm64.V4.FrameChunk.saved,
   ProofLib.Arm64.V4.FrameChunk.saved,
   ProofLib.Arm64.V4.FrameChunk.pad 8,
   ProofLib.Arm64.V4.FrameChunk.saved,
   ProofLib.Arm64.V4.FrameChunk.saved,
   ProofLib.Arm64.V4.FrameChunk.saved,
   ProofLib.Arm64.V4.FrameChunk.saved]

theorem floatToDecShortest_lower_l2_with (onExit : Arm64.Process.ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded floatToDecShortest_liveAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded floatToDecShortest_liveAtom pl)
    (hStackLe : ∀ d ∈ floatToDecShortest_callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ floatToDecShortest_callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ floatToDecShortest_dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr floatToDecShortest_liveAtom.id) ctx envCtx ccF64_gpr3v1_1
      (256 + maxCalleeStack) .sysv (FrameChunksAbLayout 256 floatToDecShortest_chunks) floatToDecShortest_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith onExit floatToDecShortest_liveAtom pl ctx
    rustStdCallConvTable ccF64_gpr3v1_1 floatToDecShortest_hints floatToDecShortest_l1 envCtx maxCalleeStack calleeStack
    rfl (fun _ h => h) hCode hVen floatToDecShortest_cert1 hStackLe hCalls hDataRefs
  change Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr floatToDecShortest_liveAtom.id) ctx envCtx
    ccF64_gpr3v1_1 (256 + maxCalleeStack) .sysv (FrameChunksAbLayout 256 floatToDecShortest_chunks)
    floatToDecShortest_l1 at hL1
  exact arm64_lower_with_of_checkRaise hL1 floatToDecShortest_cert2

theorem floatToDecShortest_lower_l2_noTpidrWith (onExit : Arm64.Process.ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [hP : SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded floatToDecShortest_liveAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded floatToDecShortest_liveAtom pl)
    (hStackLe : ∀ d ∈ floatToDecShortest_callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ floatToDecShortest_callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ floatToDecShortest_dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr floatToDecShortest_liveAtom.id) ctx envCtx ccF64_gpr3v1_1
      (256 + maxCalleeStack) .sysv (FrameChunksAbLayout 256 floatToDecShortest_chunks) floatToDecShortest_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit floatToDecShortest_liveAtom pl ctx
    rustStdCallConvTable ccF64_gpr3v1_1 floatToDecShortest_hints floatToDecShortest_l1 envCtx maxCalleeStack calleeStack
    rfl (fun _ h => h) (by decide +kernel) hCode hVen floatToDecShortest_cert1 hStackLe hCalls hDataRefs
  change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr floatToDecShortest_liveAtom.id) ctx envCtx
    ccF64_gpr3v1_1 (256 + maxCalleeStack) .sysv (FrameChunksAbLayout 256 floatToDecShortest_chunks)
    floatToDecShortest_l1 at hL1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx hP floatToDecShortest_l2 floatToDecShortest_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hP floatToDecShortest_l1 floatToDecShortest_l2
      ProofLib.V4.L2.L2Hints.default
      (by intro _ _ h; cases h)
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default])
      floatToDecShortest_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := floatToDecShortest_l1) rfl Entails.rfl hRef hL1

end VerifiedLibraries.RustStd.FloatV4
