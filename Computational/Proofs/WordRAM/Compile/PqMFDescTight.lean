/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.DescBits

/-!
# Sharp `RAMProgram 16` Description-Bit & `pqEMF` Wide-Bit Bounds (`PqMFDescTight`)

Untrusted, proofs only. Sharp `RAMProgram numRegs` bit-length bounds (`ramInstrBits16_le`,
`ramProgramBits16_le`, `ramProgramBits16_le_193`) and constant `1954` `.op` wide-bit bound.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFDescTight

open _root_.MainSecurity (RAMInstr RAMProgram natFieldBits natToBits ramInstrBits ramProgramBits)
open _root_.ReductionDsl (Ops Sig bits pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow
  natToBits_length_le_iff)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl capK)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFTbl)

theorem natFieldBits_fin16 (d : Fin numRegs) : natFieldBits d.val ≤ 10 ∧ d.val ≤ 15 := by
  have hd : d.val < 16 := by simpa [numRegs] using d.isLt
  have h : (natToBits d.val).length ≤ 4 := (natToBits_length_le_iff d.val 4).2 hd
  unfold natFieldBits; omega

theorem ramInstrBits16_le {N : Nat} (_hN : 15 ≤ N) (i : RAMInstr numRegs) :
    ramInstrBits i ≤ (44 + natFieldBits N) + wideBits N i := by
  have hWB : ∀ {v : Nat}, v ≤ fmax i → natFieldBits v ≤ natFieldBits N + wideBits N i := by
    intro v hv; unfold wideBits; split_ifs with hf
    · have := natFieldBits_mono (le_trans hv hf); omega
    · have := natFieldBits_mono hv; omega
  have hF := natFieldBits_fin16
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨op, d, a, b⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t |
      ⟨⟨a, b⟩ | ⟨a, b⟩, t⟩ | ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩
  · have := hF d; have := hWB (Nat.le_max_right d.val v); dsimp [ramInstrBits]; omega
  · have := hF d; have := hF s; dsimp [ramInstrBits]; omega
  · have := hF d; have := hF a; have := hF b; cases op <;> dsimp [ramInstrBits] <;> omega
  · have := hF d; have := hF a; dsimp [ramInstrBits]; omega
  · have := hF a; have := hF s; dsimp [ramInstrBits]; omega
  · have := hWB (v := t) le_rfl; dsimp [ramInstrBits]; omega
  · have := hF a; have := hF b
    have := hWB (le_trans (Nat.le_max_right b.val t) (Nat.le_max_right a.val _)); dsimp [ramInstrBits]; omega
  · have := hF a; have := hF b
    have := hWB (le_trans (Nat.le_max_right b.val t) (Nat.le_max_right a.val _)); dsimp [ramInstrBits]; omega
  · have := hF d; have := hF s; dsimp [ramInstrBits]; omega
  · have := hF p; have := hF l; have := hF o; have := hF n; dsimp [ramInstrBits]; omega
  · have := hF p; have := hF l; have := hF o; have := hF n
    have := hWB (Nat.le_max_left m _); dsimp [ramInstrBits]; omega
  · have := hF p; have := hF l; dsimp [ramInstrBits]; omega

theorem instrBitsSum16_le {N : Nat} (hN : 15 ≤ N) (p : RAMProgram numRegs) :
    (p.map ramInstrBits).sum ≤ p.length * (44 + natFieldBits N) + wideSum N p := by
  induction p with
  | nil => simp [wideSum]
  | cons i p ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, wideSum_cons, Nat.succ_mul]
      have := ramInstrBits16_le hN i; omega

theorem ramProgramBits16_le {N : Nat} (hN : 15 ≤ N) {p : RAMProgram numRegs}
    (hlen : p.length ≤ N) :
    ramProgramBits p ≤ 12 + natFieldBits N + p.length * (44 + natFieldBits N) + wideSum N p := by
  have hr : natFieldBits numRegs = 12 := by simpa [numRegs] using natFieldBits_two_pow 4
  have hl := natFieldBits_mono hlen; have hs := instrBitsSum16_le hN p; unfold ramProgramBits; omega

theorem ramProgramBits16_le_193 {p : RAMProgram numRegs} (hlen : p.length ≤ 2 ^ 193) :
    ramProgramBits p ≤ 402 + 434 * p.length + wideSum (2 ^ 193) p := by
  have h := ramProgramBits16_le (by decide : 15 ≤ (2 : Nat) ^ 193) hlen
  have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
  rw [h193] at h; omega

theorem bits_capK_le_w {w k : Nat} (hw : 1 ≤ w) : bits (capK w k) ≤ w :=
  PqMFTable.bits_capK_le_w hw

theorem atomicBytesTbl_bnd_386 (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (atomicBytesTbl 0 Empty w)
      (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 87 N (fun _ => 386) :=
  PqMFTable.atomicBytesTbl_bnd_386 w hw hw192 hN hwN

theorem tblBnd_mono_some {S_sig : Sig} {O : Ops S_sig}
    {t : Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl O}
    {X X' : (o : O.Op) → (O.dom o).denote → Nat}
    {R R' L L' N : Nat} {W W' : O.Op → Nat} (h : TblBnd t X R L N W)
    (hX : ∀ o v, X o v ≤ X' o v) (hR : R ≤ R') (hL : L ≤ L')
    (hW : ∀ o, (t o).isSome = true → W o ≤ W' o) : TblBnd t X' R' L' N W' :=
  CompMFTable.tblBnd_mono_isSome h hX hR hL hW

theorem pqMFTbl_bnd_1954 (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N
      (fun _ => 1954) := PqMFTable.pqMFTbl_bnd_1954 w hw hw192 hN hwN

theorem pqEMF_extWOp_1954 (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 15 ≤ N) (hwN : w ≤ N) : ExtWOp N (fun _ => 1954) (pqEMF w) :=
  withInlineE_extWOp _ _ (loopBase_extWOp pqAtomicOps hN _) (pqMFTbl_bnd_1954 w hw hw192 hN hwN)
    (fun _ => Nat.le_refl _)

end Computational.Proofs.WordRAM.Compile.PqMFDescTight
