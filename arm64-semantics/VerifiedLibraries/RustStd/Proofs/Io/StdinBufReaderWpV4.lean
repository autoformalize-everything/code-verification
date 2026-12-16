/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.Io.StdinBufReaderV4
public import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreWpV4
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Erased WP Proof for `<BufReader<StdinRaw> as Read>::read_to_end` (`StdinBufReaderWpV4`)

Reusable, `Arm64CallCfg`-polymorphic V4 erased WP proof for `bufReaderStdinReadToEnd_l2`
on the empty-buffer (`pos = 0, filled = 0`) + empty-`Vec<u8>` path, shared by
`StdinReadToEndBase.bufreader_stdin_read_to_end_atom_ok` and
`StdinPool.bufreader_stdin_read_pool_init_atom_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

theorem bufReaderStdinReadToEnd_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (brPtr bufPtr vecPtr : BitVec 64) (dqBr : Dfrac) (lenVal : BitVec 64)
    (drSpec : V4CallSpec SepProp) (drPreRest drPostRest frame : SepProp)
    (post : List Val → SepProp) (tailPost : List Val → SepProp)
    (hDrCall : envCtx.calls 0 (ccId_gpr 2 2) drSpec)
    (hDrPre : (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ drPreRest) ⊢
      drSpec.pre [.int .w64 vecPtr, .int .w64 0#64])
    (hDrPost : ∀ rv, drSpec.post [.int .w64 vecPtr, .int .w64 0#64] rv ⊢
      ⌜rv = [.int .w64 0#64, .int .w64 lenVal]⌝ ∗ drPostRest)
    (hPost : (ptsToU64 brPtr dqBr bufPtr ∗
              ptsToU64 (brPtr + 16#64) .full 0#64 ∗
              ptsToU64 (brPtr + 24#64) .full 0#64 ∗
              drPostRest ∗
              frame) ⊢ post [.int .w64 0#64, .int .w64 lenVal]) :
    (ptsToU64 brPtr dqBr bufPtr ∗
     ptsToU64 (brPtr + 16#64) .full 0#64 ∗
     ptsToU64 (brPtr + 24#64) .full 0#64 ∗
     ptsToU64 vecPtr .full 0#64 ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
     drPreRest ∗
     frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg bufReaderStdinReadToEnd_l2 ab post tailPost onExit
      [.int .w64 brPtr, .int .w64 vecPtr] := by
  unfold wpFnTerm
  -- Block 0: load br[+24], br[+16], vec[+16], vec[+0], br[+0]; check 0 <= 0 -> block 2
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 vecPtr, .int .w64 brPtr] _
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (brPtr + 24#64) .full
    (leBytes64 0#64) (.int .w64 0#64) (by simp [envGet]) rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (vecPtr + 16#64) .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ (brPtr + 16#64) .full
    (leBytes64 0#64) (.int .w64 0#64) (by simp [envGet]) rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 11 _ _ _ _ _ vecPtr .full
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 13 _ _ _ _ _ brPtr dqBr
    (leBytes64 bufPtr) (.int .w64 bufPtr) (by simp [envGet]) rfl (decodeLE_leBytes64 bufPtr)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  -- Block 2: cmp eq (0, 0) = true -> block 4
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 4: store 0 to br+16, br+24, vec+16; call default_read_to_end(vecPtr, 0); check ok -> block 8
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 6 1 _ _ _ _ _ (brPtr + 16#64)
    (leBytes64 0#64) (leBytes64 0#64) rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 8#64) rfl ?_
  have ha24 : (brPtr + 16#64) + 8#64 = brPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 (brPtr + 24#64))
    (by change Val.int .w64 ((brPtr + 16#64) + 8#64) = Val.int .w64 (brPtr + 24#64); rw [ha24]) ?_
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 0 2 _ _ _ _ _ (brPtr + 24#64)
    (leBytes64 0#64) (leBytes64 0#64) rfl rfl rfl (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_store_full_at envCtx cfg ab onExit .w64 0 8 _ _ _ _ _ (vecPtr + 16#64)
    (leBytes64 0#64) (leBytes64 0#64) (by simp [envGet]) rfl rfl (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  let Fcall : SepProp :=
    ptsToU64 brPtr dqBr bufPtr ∗
    ptsToU64 (brPtr + 16#64) .full 0#64 ∗
    ptsToU64 (brPtr + 24#64) .full 0#64 ∗
    frame
  refine wpOps_call_at envCtx cfg ab onExit 0 12 [9, 0] _ _ _ drSpec _ Fcall
    [.int .w64 vecPtr, .int .w64 0#64] (by simp [envGetList, envGet]) hDrCall
    (Entails.trans (by dsimp only [Fcall]; sep_cancel) (sepConj_mono_left Fcall hDrPre)) ?_
  intro rvDr
  refine Entails.trans (sepConj_mono_right Fcall (hDrPost rvDr)) ?_
  rw [sepConj_comm Fcall, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvDr => ?_
  subst hrvDr
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 8: push 0#64, br 10 [0, 2, 1]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 10: add lenVal + 0, ret [0#64, lenVal]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.sub_zero, BitVec.zero_add]
  refine Entails.trans ?_ hPost
  dsimp only [Fcall]; sep_cancel

end VerifiedLibraries.RustStd

end
