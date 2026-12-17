/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListSearch  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListMap  -- proof-setup: allow-public-import

/-! # Concrete loop base `ExtCode` and `ExtOK` of its macro extension (`LoopBaseExt`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.LoopBaseExt

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (Sig Ops)
open ExprCompile (ExtCode ExtOK)
open MacroExt (MacroSpec macroExtCode gen_op)
open Templates.ListSearch
  (codeFindB findBLen findBReq codeAnyB anyBLen anyBReq gen_findB gen_anyB)
open Templates.ListMap
  (codeMapB mapBLen mapBReq gen_mapB codeFoldrB foldrBLen foldrBReq gen_foldrB)

/-- Loop base `ExtCode O` (`ListSearch` + `ListMap`; placeholder `.op`). -/
@[expose] def loopBase {S : Sig} (O : Ops S) : ExtCode O where
  findB := codeFindB; findBLen := findBLen; findBReq := findBReq
  anyB := codeAnyB; anyBLen := anyBLen; anyBReq := anyBReq
  mapB := codeMapB; mapBLen := mapBLen; mapBReq := mapBReq
  foldrB := codeFoldrB; foldrBLen := foldrBLen; foldrBReq := foldrBReq
  op _ ga _ := ga; opLen _ la := la; opReq _ ra := ra; opX _ _ := 0

/-- `ExtOK` of the macro extension of `loopBase` at any `28 ≤ B`. -/
theorem macroLoopExtOK {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (I : (o : O.Op) → MacroSpec w M enc o)
    (hB : 28 ≤ B) : ExtOK w M enc B (macroExtCode (loopBase O) I) where
  findB_ok K l q _ _ _ _ _ _ _ _ hl hq := gen_findB K l q hl hq (by omega)
  anyB_ok K l q _ _ _ _ _ _ _ _ hl hq := gen_anyB K l q hl hq (by omega)
  mapB_ok K l f _ _ _ _ _ _ _ _ hl hf := gen_mapB K l f hl hf hB
  foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf := gen_foldrB K l z f hl hz hf (by omega)
  op_ok o a ga la ra Xa hA := gen_op o (I o) (by omega) a ga la ra Xa hA

end Computational.Proofs.WordRAM.Compile.LoopBaseExt
