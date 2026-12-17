/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueryInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordSpecSum  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LoopBaseExt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqOpCode  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.AtomicTablesHonest  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoCapTables  -- proof-setup: allow-public-import

/-! # PQXDH macro-table and base `ExtCode` wiring (`PqSingleStage`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqSingleStage

open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Ty pqAtomicSig pqAtomicOps pqAtomicSamplers opSampMacros)
open DslBitCodecProofs (atomicSig_lawful lawfulBitCodec_empty)
open ExprCompile (ExtCode ExtOK)
open MacroExt (macroW0 macroExtCode)
open MacroWordSpecSum (wordMacroSpecSum)
open MacroWordAtomic (atomicLeafIO_empty pqAtomicOps_shape)
open LoopBaseExt (loopBase macroLoopExtOK)
open PqOpCode (pqOpEnc pqOpDec pqOpDec_enc')
open PqQueryInst (pbTy encode_uint8_list_length)
open MacroWord.Ser (sEnc)
open GsuppFiniteA (wfit)

theorem pqLawful : DslBitCodecProofs.SigCodec.Lawful pqAtomicSig :=
  atomicSig_lawful 0 Empty lawfulBitCodec_empty

abbrev pqM (w : Nat) : RAMMacros := opSampMacros w pqAtomicOps pqAtomicSamplers pqOpEnc pqOpDec

@[expose] def pqE (w : Nat) (hw : 64 ≤ w) : ExtCode pqAtomicOps :=
  macroExtCode (loopBase pqAtomicOps)
    (wordMacroSpecSum (X := pqAtomicSamplers) w (show macroW0 ≤ w from hw) pqLawful
      (atomicLeafIO_empty 0) pqOpEnc pqOpDec pqOpDec_enc' pqAtomicOps_shape.noTbl)

theorem pq_extOK (w : Nat) (hw : 64 ≤ w) : ExtOK w (pqM w) sEnc 35 (pqE w hw) :=
  macroLoopExtOK (B := 35) _ (by omega)

theorem wfit_of_pbTy : ∀ (t : Ty pqAtomicSig), pbTy t = true → wfit t
  | .base b, h => by
      cases b with
      | pbytes n =>
          intro x
          show (x.length + n - 1) / n ≤
            (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) x).length
          rw [encode_uint8_list_length]; apply Nat.div_le_of_le_mul
          have : (n : Nat) * (9 * x.length + 1) = 9 * ((n : Nat) * x.length) + n := by ring
          have : x.length ≤ (n : Nat) * x.length := Nat.le_mul_of_pos_left _ n.pos
          have := n.pos; omega
      | _ => simp [pbTy] at h
  | .unit, _ | .bool, _ => trivial
  | .opt t, h => wfit_of_pbTy t h
  | .prod t u, h => by
      simp only [pbTy, Bool.and_eq_true] at h; exact ⟨wfit_of_pbTy t h.1, wfit_of_pbTy u h.2⟩
  | .nat, h | .sum _ _, h | .list _, h | .tbl _, h => by simp [pbTy] at h

end Computational.Proofs.WordRAM.Compile.PqSingleStage
