/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Dfrac
public import ProofLib.Core.SyscallDefsCore
public import ProofLib.Core.SyscallFsDefsCore
public import ProofLib.Core.WorldBase
public import ProofLib.Core.LinuxWorld
public import ProofLib.Core.VaSlotsCore
public import ProofLib.Core.SyscallArch
public import ProofLib.Core.LinuxMemHelpers
public import ProofLib.Core.ModelBasicSyscallsCore
public import ProofLib.Core.ModelSignalSyscallsCore
public import ProofLib.Core.ModelSyscallsPpollCore
public import ProofLib.Core.ModelOracleSyscallsCore
public import ProofLib.Core.ModelFileSyscallsCore
public import ProofLib.Core.ModelInteractiveSyscallsCore
public import ProofLib.Core.ModelReadvCore
public import ProofLib.Core.ModelVmSyscallsCore
public import ProofLib.Core.ModelVmProtectCore
public import ProofLib.Core.ModelVmRemapCore
public import ProofLib.Core.ModelVmMadviseCore
public import ProofLib.Logic.SyscallsCore
public import ProofLib.ABI.StructPack
public import ProofLib.ABI.V2.Generic
public import ProofLib.ABI.V2.CAbiArch
public import ProofLib.Object.TypesCore
public import ProofLib.Object.StaticTypesCore
public import ProofLib.Object.ElfSliceCore
public import ProofLib.Process.FastElfCore
public import ProofLib.Process.ElfInitCore
public import ProofLib.Sep.Tree
public import ProofLib.Sep.SpatialPlanner
public import ProofLib.Sep.TacticsCore
public import ProofLib.IPM.CorePkg
public import ProofLib.Specs.AllocatorCore
public import ProofLib.Fulminate
public import ProofLib.Meta.Compat
public import ProofLib.VDec.IR.BV
public import ProofLib.VDec.IR.SimdPure
public import ProofLib.VDec.IR.Syntax
public import ProofLib.VDec.IR.World
public import ProofLib.VDec.IR.WPGeneric
public import ProofLib.VDec.Extract.Pure
public import ProofLib.VDec.Extract.State
public import ProofLib.VDec.Extract.Monadic
public import ProofLib.VDec.Extract.SoundW
public import ProofLib.VDec.Extract.StateSoundW
public import ProofLib.VDec.Extract.MonadicSoundW
public import ProofLib.VDec.Extract.MonadicRefinesCore
public import ProofLib.VDec.Extract.MProgTheoryCore
public import ProofLib.VDec.High.Control
public import ProofLib.VDec.High.LoopCtx
public import ProofLib.VDec.High.FuseCore
public import ProofLib.VDec.High.NormCore
public import ProofLib.VDec.High.LensCore
public import ProofLib.VDec.Transfer.ImperativeCore
public import ProofLib.VDec.Transfer.SimCore
public import ProofLib.VDec.Transfer.CallLoopCore
public import ProofLib.VDec.Transfer.FunctionalizeCore
public import ProofLib.VDec.Transfer.AutoEquivCore
public import ProofLib.VDec.Transfer.MemIntrinsicsCore
public import ProofLib.VDec.Transfer.CrossOptCore
public import ProofLib.VDec.V2.WPGeneric
public import ProofLib.VDec.V2.SoundGeneric
public import ProofLib.VDec.V2.TacticsGeneric
public import ProofLib.Core.GroundDefs
public import ProofLib.Core.MachineSemanticsCore
import ProofLib.Core.WorldCore
public import ProofLib.Effects.TheoryCore
public import ProofLib.Object.FastString
public import ProofLib.Object.ReifyAtom
public import ProofLib.SymExec.FnRegistryCore
public import ProofLib.TrustedClosure
public import ProofLib.Logic.SepPropCore
public import ProofLib.Logic.WorldCore
public import ProofLib.Sep.FocusCore
public import ProofLib.Sep.ArrayCore
public import ProofLib.Sep.StackFrameCore
public import ProofLib.Object.RelocCore
public import ProofLib.Object.ElfSliceRelocCore
public import ProofLib.Object.PlacementTransportCore
public import ProofLib.Process.FastElfRelocCore
public import ProofLib.Process.FastPlacementCore
public import ProofLib.ABI.RodataRelocCore
public import ProofLib.Process.ElfInitWorldCore
public import ProofLib.Process.StaticCarveCore
import ProofLib.Core.GroundBridgeCore
import ProofLib.Core.GenericModelCore
import ProofLib.Core.ModelCore
import ProofLib.Core.ModelEffectsCore
import ProofLib.Core.ModelReactiveServer
import ProofLib.Core.ModelReactiveServerEff
public import ProofLib.Core.ObjUnitCore
public import ProofLib.ABI.V2.FnSpecAtCore
public import ProofLib.ABI.RustReprCore
public import ProofLib.Codec.ProstCore
public import ProofLib.Effects.HoareCore
public import ProofLib.Effects.ProcessCore
public import ProofLib.Effects.ABICore
public import ProofLib.Effects.TacticsCore
public import ProofLib.SymExec.InvFrameCore
import ProofLib.Logic.CoreGeneric
public import ProofLib.Logic.GenericCore
public import ProofLib.Logic.HoareCore
public import ProofLib.Sep.MemBridgeCore
public import ProofLib.IPM.WorldBridgeCore

/-!
# ISA-Agnostic ProofLib Core Umbrella (`ProofLib.Core.Pkg`)

Plugin root for `ProofLibCore` inside the zero-ISA `ProofLib/Core` Lake package.
-/
