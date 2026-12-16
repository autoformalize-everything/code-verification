/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileCodec2PP  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqCodecFits  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqIteNatSafe  -- proof-setup: allow-public-import

/-!
# Compatibility import barrel (`PqCodecSzChk`)

Retained for downstream `Form1` barrel imports (`PqTagCapAuthClosed`).
-/
