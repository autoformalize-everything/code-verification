/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.Testing.V4.Pilots.MicroCert1
import ProofLib.Arm64.Testing.V4.Pilots.MicroCert2
import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.Tactics

/-!
# ProofLib V4 Micro Pilot (`<100i`, `LeakModel.erased`)

End-to-end functional correctness, memory safety, `L1 -> L2` raising (`raiseFn_refines`),
`RegionLift` (`regionLift_loop`) + `Origins`, `AbiCallOk` / `FnSpecAt` lifting, and 2-call
composition (`v4_call_with` / `v4_frame` / `v4_origin_rw`) for `asciiUpperBuf`, `countDelims`,
`byteCopy`, and `upperThenCount`.
-/

set_option autoImplicit false
namespace ProofLib.Arm64.Testing.V4.Pilots.MicroPilot
open AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.Pilots.Micro

private abbrev L : AtomSep.IPM.IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep
private abbrev unitSpec : ShallowState Unit SepProp := ShallowState.unit (L := L)

/-! ## Section 0: L1→L2 Raising Refinements & Shared Helpers -/

def arm64RawTableEntries : List RawTableEntry := [
  ⟨Arm64RawId.aese.toRawId, .pureDet, .ditSafe, [.v128]⟩, ⟨Arm64RawId.aesd.toRawId, .pureDet, .ditSafe, [.v128]⟩,
  ⟨Arm64RawId.aesmc.toRawId, .pureDet, .ditSafe, [.v128]⟩, ⟨Arm64RawId.aesimc.toRawId, .pureDet, .ditSafe, [.v128]⟩,
  ⟨Arm64RawId.pmull64.toRawId, .pureDet, .ditSafe, [.v128]⟩, ⟨Arm64RawId.sha256h.toRawId, .pureDet, .ditSafe, [.v128]⟩,
  ⟨Arm64RawId.simdCnt16B.toRawId, .pureDet, .ditSafe, [.v128]⟩, ⟨Arm64RawId.fdivF64.toRawId, .pureDet, .varTime, [.v128]⟩,
  ⟨Arm64RawId.fsqrtF64.toRawId, .pureDet, .varTime, [.v128]⟩, ⟨Arm64RawId.smulh.toRawId, .pureDet, .ditSafe, [.int .w64]⟩,
  ⟨Arm64RawId.umulh.toRawId, .pureDet, .ditSafe, [.int .w64]⟩, ⟨Arm64RawId.simdSqadd16B.toRawId, .pureDet, .leakInputs, [.v128]⟩]

theorem arm64RawTableEntries_consistent : RawTableConsistent arm64V4Arch (rawTableLookup arm64RawTableEntries) := by
  intro id entry hLookup; rw [arm64V4Arch_rawTable]
  match id with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simpa [rawTableLookup, arm64RawTableEntries, arm64RawTable, Arm64RawId.toRawId, Arm64RawId.ofRawId?] using hLookup
  | _ + 12 => simp [rawTableLookup, arm64RawTableEntries, Arm64RawId.toRawId] at hLookup

def arm64ErasedHints : L2Hints := L2Hints.canonical .erased [] arm64RawTableEntries
def asciiUpperBuf_raised : V4Fn := raiseFn .erased asciiUpperBuf_l1 arm64ErasedHints
def countDelims_raised : V4Fn := raiseFn .erased countDelims_l1 arm64ErasedHints
def byteCopy_raised : V4Fn := raiseFn .erased byteCopy_l1 arm64ErasedHints
private def fnOpCount (fn : V4Fn) : Nat := fn.blocks.foldl (fun acc b => acc + b.ops.length) 0

/-- Lean `raiseFn` refines `L1` for all three micro atoms; unlike Rust `*_l2` (`algebraicSimplify = 0`),
Lean `raiseFn` also runs `algebraicSimplify`, strictly shrinking op counts (`28→19`, `24→17`, `41→29`). -/
theorem micro_l1_to_raised_refines (ctx : SepProp) (hPers : arm64V4Arch.logic.Persistent ctx) :
    FnRefines arm64V4Arch .erased ctx hPers asciiUpperBuf_raised asciiUpperBuf_l1 ∧
    FnRefines arm64V4Arch .erased ctx hPers countDelims_raised countDelims_l1 ∧
    FnRefines arm64V4Arch .erased ctx hPers byteCopy_raised byteCopy_l1 :=
  let r := fun fn => raiseFn_refines _ .erased ctx hPers fn arm64ErasedHints (rodataCtxOk_nil _ ctx) arm64RawTableEntries_consistent
  ⟨r _, r _, r _⟩

theorem micro_raised_wf_and_vs_rust_l2 :
    (asciiUpperBuf_raised.wf arm64RawTable asciiUpperBuf_callConvs.sigOf = true ∧ countDelims_raised.wf arm64RawTable countDelims_callConvs.sigOf = true ∧ byteCopy_raised.wf arm64RawTable byteCopy_callConvs.sigOf = true) ∧
    (fnOpCount asciiUpperBuf_raised < fnOpCount asciiUpperBuf_l2 ∧ fnOpCount countDelims_raised < fnOpCount countDelims_l2 ∧ fnOpCount byteCopy_raised < fnOpCount byteCopy_l2) ∧
    (checkRaise .erased asciiUpperBuf_l1 arm64ErasedHints asciiUpperBuf_l2 = false ∧ checkRaise .erased countDelims_l1 arm64ErasedHints countDelims_l2 = false ∧ checkRaise .erased byteCopy_l1 arm64ErasedHints byteCopy_l2 = false) := by decide

@[expose] public def upperByte (b : BitVec 8) : BitVec 8 := if 0x61#8 ≤ b ∧ b ≤ 0x7a#8 then b - 0x20#8 else b
@[expose] public def countNl (bs : Bytes) : Nat := bs.countP (· == 0x0a#8)

private theorem countNl_map_upperByte (bs : Bytes) : countNl (bs.map upperByte) = countNl bs := by
  simp only [countNl, List.countP_map]; congr 1; funext b; dsimp only [Function.comp_apply, upperByte]; split
  · rw [beq_eq_false_iff_ne.mpr (by bv_omega : b - 0x20#8 ≠ 0x0a#8), beq_eq_false_iff_ne.mpr (by bv_omega : b ≠ 0x0a#8)]
  · rfl
private theorem countNl_take_succ (bs : Bytes) (i : Nat) (hi : i < bs.length) :
    countNl (bs.take (i + 1)) = countNl (bs.take i) + if bs[i] == 0x0a#8 then 1 else 0 := by
  simp only [countNl, List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
private theorem upperByte_cond_iff (b : BitVec 8) :
    BitVec.ult 0x19#32 (b.zeroExtend 32 - 0x61#32) = !(decide (0x61#8 ≤ b ∧ b ≤ 0x7a#8)) := by
  by_cases h : 0x61#8 ≤ b ∧ b ≤ 0x7a#8
  · rw [decide_eq_true h, Bool.not_true]; exact decide_eq_false (by bv_omega)
  · rw [decide_eq_false h, Bool.not_false]; exact decide_eq_true (by bv_omega)
private theorem select_nl_step (b : BitVec 8) (c : Nat) :
    (if (b.zeroExtend 32 != 0x0a#32) then BitVec.ofNat 64 c else BitVec.ofNat 64 c + 1#64) =
      BitVec.ofNat 64 (c + if b == 0x0a#8 then 1 else 0) := by
  by_cases h : b = 0x0a#8
  · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact (BitVec.ofNat_add c 1).symm
  · rw [bne, beq_eq_false_iff_ne.mpr (by bv_omega : b.zeroExtend 32 ≠ 0x0a#32), beq_eq_false_iff_ne.mpr h]; simp
private theorem bv_toNat_ofNat_lt {k : Nat} (hlt : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
private theorem bv_sub_one_ofNat {k : Nat} (hk : 0 < k) (hlt : k < 2 ^ 64) : BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, bv_toNat_ofNat_lt hlt, bv_toNat_ofNat_lt (by omega : k - 1 < 2 ^ 64), BitVec.toNat_ofNat]; omega
private theorem bv_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun hc =>
  hne (by have := congrArg BitVec.toNat hc; rwa [bv_toNat_ofNat_lt ha, bv_toNat_ofNat_lt hb] at this)
private theorem bv_sub1_add {base : BitVec 64} {k : Nat} (hk : 0 < k) (hlt : k < 2 ^ 64) : (base - 1#64) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k - 1) := by
  rw [← bv_sub_one_ofNat hk hlt]; bv_omega
private theorem arm64_empL (P : SepProp) : arm64V4Arch.logic.sepConj AtomSep.emp P = P := AtomSep.emp_sepConj P
private theorem iw_unit (w : WorldState Unit) : Shallow.interpWorld (L := arm64V4Arch.logic) unitSpec w = Shallow.interp w.mem := interpWorld_unit_eq (L := L) w
private theorem drop_frame {P F : SepProp} : (P ∗ F) ⊢ P := L.entails_trans (L.sepConj_mono_right P (L.affine_elim F)) (AtomSep.Entails.of_eq (L.sepConj_emp P))
private theorem wand_frame_close {A B F : SepProp} : (((A -∗ B) ∗ F) ∗ A) ⊢ (B ∗ F) :=
  AtomSep.Entails.trans (by sep_perm : (((A -∗ B) ∗ F) ∗ A) ⊢ ((A ∗ (A -∗ B)) ∗ F)) (L.sepConj_mono_left F (L.sepImp_mp_symm A B))
private theorem resolves_single {os : Origins} {oid i : Nat} {o : Origin} (ho : os[oid]? = some (some o)) (hnw : o.ext.NoWrap) (hi : i < o.ext.len) :
    Resolves os (o.ext.base + BitVec.ofNat 64 i) 1 ⟨oid, i, 1⟩ := ⟨rfl, o, ho, hnw, by dsimp; omega, rfl⟩
private theorem writable_single {os : Origins} {oid i : Nat} {base : BitVec 64} {n : Nat} (ho : os[oid]? = some (some ⟨.mut, ⟨base, n⟩⟩)) (hnw : base.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    Writable os ⟨oid, i, 1⟩ := ⟨⟨.mut, ⟨base, n⟩⟩, ho, rfl, hnw, by dsimp; omega⟩
private theorem readSlice_single_eq (st : MemState) (oid i : Nat) (b : BitVec 8) (h : (st.bytes oid)[i]? = some b) : st.readSlice ⟨oid, i, 1⟩ = [b] := by
  simp only [MemState.readSlice]
  cases Nat.lt_or_ge i (st.bytes oid).length with
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h
  | inl hlt => have hg : (st.bytes oid)[i] = b := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt]; exact h); rw [← hg, List.drop_eq_getElem_cons hlt]; rfl
private theorem writeOrigin_self_eq (st : MemState) (oid : OriginId) : st.writeOrigin oid (st.bytes oid) = st := by
  cases st; simp only [MemState.writeOrigin, MemState.mk.injEq, true_and]; funext j; by_cases h : j = oid <;> simp [h]
private theorem writeSlice_of_writeOrigin (st : MemState) (oid i : Nat) (bs : Bytes) (b : BitVec 8) :
    (st.writeOrigin oid bs).writeSlice ⟨oid, i, 1⟩ [b] = st.writeOrigin oid (bs.take i ++ [b] ++ bs.drop (i + 1)) := by
  cases st; simp only [MemState.writeSlice, MemState.writeOrigin, MemState.mk.injEq, true_and]; funext j; by_cases h : j = oid
  · subst h; simp [spliceBytes, List.append_assoc]
  · simp [h]
private theorem list_step_replace {a b : Bytes} {i : Nat} {x : BitVec 8} (ha : a.length = i) :
    (a ++ b.drop i).take i ++ [x] ++ (a ++ b.drop i).drop (i + 1) = a ++ [x] ++ b.drop (i + 1) := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), List.drop_append, ha,
    List.drop_of_length_le (by omega), List.nil_append, show i + 1 - i = 1 by omega, List.drop_drop, Nat.add_comm]
private theorem list_bwd_step {dst src : Bytes} {k : Nat} (hk : 1 ≤ k) (hd : k ≤ dst.length) (hs : k ≤ src.length) :
    let cur := dst.take k ++ src.drop k; cur.take (k - 1) ++ [src[k - 1]] ++ cur.drop k = dst.take (k - 1) ++ src.drop (k - 1) := by
  intro cur; have hl : (dst.take k).length = k := by rw [List.length_take]; omega
  have hds : src.drop (k - 1) = src[k - 1] :: src.drop k := by simpa [show k - 1 + 1 = k by omega] using List.drop_eq_getElem_cons (l := src) (i := k - 1) (by omega)
  rw [show cur.take (k - 1) = dst.take (k - 1) by rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (by omega)],
    show cur.drop k = src.drop k by rw [List.drop_append, hl, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero],
    List.append_assoc, List.singleton_append, ← hds]

section V4Helpers
variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}

private theorem arm64_wpOp_pure (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → SepProp) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop (envGetList env args) :: env) :=
  wpOp_pure_erased_eq arm64V4Arch envCtx cfg ab onExit pop args env k

local macro "v4_step_pure" : tactic =>
  `(tactic| simp only [wpOps, arm64_wpOp_pure, wpTerm, evalCorePureOp, evalBinOp, evalCmpPred,
    envGetList, envGet, argAt, Val.asInt, Val.asBool, W.bits, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.getD, List.map, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, dite_true, arm64V4Arch_emitLeak_erased, arm64_empL])

private theorem wpOp_load_w8_origin {addrVar : VarId} {env : List Val} {k : List Val → SepProp}
    {st : MemState} {s : Slice} {o : Origin} {b : BitVec 8} {F : SepProp}
    (ho : st.origins[s.origin]? = some (some o)) (hres : Resolves st.origins (envGet env addrVar).as64 1 s)
    (hws : st.WellSized) (hb : st.readSlice s = [b]) (hK : (Shallow.interp st ∗ F) ⊢ k (.int .w8 b :: env)) :
    (Shallow.interp st ∗ F) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar) env k := by
  have hFoc := interp_focus_read (L := L) ho hres hws; rw [hb] at hFoc
  refine AtomSep.Entails.trans (L.sepConj_mono_left F hFoc) ?_
  have hStep := wpOp_load_intro arm64V4Arch .erased envCtx cfg ab onExit .w8 addrVar env k o.kind.dq [b] rfl
    (P := (AtomSep.ptsTo (envGet env addrVar).as64 o.kind.dq [b] -∗ Shallow.interp st) ∗ F)
    (by rw [show Val.decodeLE .w8 [b] = .int .w8 b by simp only [Val.decodeLE, List.getD, List.getElem?_cons_zero, Option.getD_some]]; exact AtomSep.Entails.trans wand_frame_close hK)
  rw [arm64V4Arch_emitLeak_erased, arm64_empL] at hStep; exact AtomSep.Entails.trans (AtomSep.Entails.of_eq (L.sepConj_assoc _ _ _)) hStep

private theorem wpOp_store_w8_origin {addrVar valVar : VarId} {env : List Val} {k : List Val → SepProp}
    {st : MemState} {s : Slice} {oldB b : BitVec 8} {F : SepProp}
    (hw : Writable st.origins s) (hres : Resolves st.origins (envGet env addrVar).as64 1 s)
    (hws : st.WellSized) (hold : st.readSlice s = [oldB]) (hval : Val.encodeLE .w8 (envGet env valVar) = [b])
    (hK : (Shallow.interp (st.writeSlice s [b]) ∗ F) ⊢ k env) :
    (Shallow.interp st ∗ F) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar) env k := by
  have hFoc := interp_focus_write (L := L) hw hres hws; rw [hold] at hFoc
  refine AtomSep.Entails.trans (L.sepConj_mono_left F hFoc) ?_
  have hStep := wpOp_store_intro_full arm64V4Arch .erased envCtx cfg ab onExit .w8 addrVar valVar env k [oldB] rfl
    (P := (∀ₛ newBs : Bytes, ⌜newBs.length = 1⌝ -∗ AtomSep.ptsTo (envGet env addrVar).as64 .full newBs -∗ Shallow.interp (st.writeSlice s newBs)) ∗ F)
    (by rw [hval]
        have h1 : (AtomSep.emp ∗ (⌜([b] : Bytes).length = 1⌝ -∗ AtomSep.ptsTo (envGet env addrVar).as64 .full [b] -∗ Shallow.interp (st.writeSlice s [b]))) ⊢ _ :=
          AtomSep.Entails.trans (L.sepConj_mono_left _ (L.pure_intro rfl)) (L.sepImp_mp_symm _ _)
        rw [AtomSep.emp_sepConj] at h1
        exact AtomSep.Entails.trans (L.sepConj_mono_left _ (L.sepConj_mono_left _ (L.entails_trans (L.sepForallT_elim _ [b]) h1)))
          (AtomSep.Entails.trans wand_frame_close hK))
  rw [arm64V4Arch_emitLeak_erased, arm64_empL] at hStep; exact AtomSep.Entails.trans (AtomSep.Entails.of_eq (L.sepConj_assoc _ _ _)) hStep

private theorem rl_seq1 {fn : V4Fn} {post : List Val → SepProp} {blks outs : List BlockId} {b0 b1 : BlockId} {pre mid : List Val → WorldState Unit → Prop} {exitP : RegionPost Unit}
    (h1 : RegionLift arm64V4Arch .erased envCtx cfg fn ab post post onExit unitSpec { entry := b0, bodyBlocks := blks, exits := [b1] } pre (fun b a w => b = b1 ∧ mid a w))
    (h2 : RegionLift arm64V4Arch .erased envCtx cfg fn ab post post onExit unitSpec { entry := b1, bodyBlocks := blks, exits := outs } mid exitP) :
    RegionLift arm64V4Arch .erased envCtx cfg fn ab post post onExit unitSpec { entry := b0, bodyBlocks := blks, exits := outs } pre exitP :=
  regionLift_seq (A := arm64V4Arch) (lm := .erased) (rv₁ := { entry := b0, bodyBlocks := blks, exits := [b1] }) (rvOut := { entry := b0, bodyBlocks := blks, exits := outs }) rfl h1
    (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact regionLift_weaken h2 (fun _ _ h => h.2) (fun _ _ _ _ h => h))

private theorem rl_seq2 {fn : V4Fn} {post : List Val → SepProp} {blks outs : List BlockId} {b0 b1 b2 : BlockId} {pre p1 p2 : List Val → WorldState Unit → Prop} {exitP : RegionPost Unit} (hNe : b1 ≠ b2)
    (h0 : RegionLift arm64V4Arch .erased envCtx cfg fn ab post post onExit unitSpec { entry := b0, bodyBlocks := blks, exits := [b1, b2] } pre (fun b a w => (b = b1 ∧ p1 a w) ∨ (b = b2 ∧ p2 a w)))
    (h1 : RegionLift arm64V4Arch .erased envCtx cfg fn ab post post onExit unitSpec { entry := b1, bodyBlocks := blks, exits := outs } p1 exitP)
    (h2 : RegionLift arm64V4Arch .erased envCtx cfg fn ab post post onExit unitSpec { entry := b2, bodyBlocks := blks, exits := outs } p2 exitP) :
    RegionLift arm64V4Arch .erased envCtx cfg fn ab post post onExit unitSpec { entry := b0, bodyBlocks := blks, exits := outs } pre exitP :=
  regionLift_seq (A := arm64V4Arch) (lm := .erased) (rv₁ := { entry := b0, bodyBlocks := blks, exits := [b1, b2] }) (rvOut := { entry := b0, bodyBlocks := blks, exits := outs }) rfl h0 (fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
    · exact regionLift_weaken h1 (by rintro _ _ (⟨_, h⟩ | ⟨h, _⟩); exact h; exact absurd h hNe) (fun _ _ _ _ h => h)
    · exact regionLift_weaken h2 (by rintro _ _ (⟨h, _⟩ | ⟨_, h⟩); exact absurd h.symm hNe; exact h) (fun _ _ _ _ h => h))

private theorem lift_unit_region {onExit0 : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {sig : CallSig} {fnLo : V4Fn} {blks : List BlockId} {st0 : MemState} {expectedArgs : List Val} {spec : V4CallSpec SepProp}
    (hEntry : (raiseFn .erased fnLo arm64ErasedHints).entry = 0) (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreservedFor .sysv rb rb') (hPreEq : ∀ a, spec.pre a = (⌜a = expectedArgs⌝ ∗ Shallow.interp st0))
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed fnLo)
    (hLift : ∀ (a : List Val) (ab : AllocaId → BitVec 64), RegionLift arm64V4Arch .erased envCtx cfg (raiseFn .erased fnLo arm64ErasedHints) ab
        (spec.post a) (spec.post a) (fun out _ => onExit0 out) unitSpec { entry := 0, bodyBlocks := blks, exits := [] } (fun a' w => a' = expectedArgs ∧ w.mem = st0) (fun _ _ _ => False)) :
    AbiCallOk onExit0 entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) .sysv ∧ (ctx ⊢ FnSpecAt onExit0 entry (V4CallSpec.toCallSpec sig spec)) := by
  have hL2 : Arm64FnLowerSound entry ctx envCtx cfg cc stackNeed (raiseFn .erased fnLo arm64ErasedHints) :=
    Arm64FnLowerSound.of_refines (ctxRef := AtomSep.emp) (hPers := pers_emp_persistent arm64V4Arch.logic) (L.affine_elim ctx)
      (raiseFn_refines _ .erased AtomSep.emp (pers_emp_persistent _) fnLo arm64ErasedHints (rodataCtxOk_nil _ _) arm64RawTableEntries_consistent) hLower
  have hPre : ∀ a, spec.pre a ⊢ ∃ₛ w : WorldState Unit, ⌜a = expectedArgs ∧ w.mem = st0⌝ ∗ Shallow.interpWorld (L := L) unitSpec w := by
    intro a; rw [hPreEq a]; apply L.pure_sepConj_elim_left; intro ha
    refine L.entails_trans ?_ (L.sepExistsT_intro _ ⟨st0, ()⟩); rw [interpWorld_unit_eq]; exact L.pure_sepConj_intro_left ⟨ha, rfl⟩ (L.entails_refl _)
  exact ⟨abiCallOk_of_regionLift hEntry.symm rfl hPres hL2 hPre hLift, fnSpecAt_of_regionLift hEntry.symm rfl hSig hPres hL2 hPre hLift⟩

/-! ## Section 1: `asciiUpperBuf` (`RegionLift` + `Origins` → `AbiCallOk` & `FnSpecAt`) -/

@[expose] public def asciiUpperBufCallSpec (st0 : MemState) (oid : OriginId) (base : BitVec 64) (n : Nat) : V4CallSpec SepProp where
  cc := ccIdCustomKernel2Ptr
  pre := fun args => ⌜args = [.int .w64 base, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗ Shallow.interp st0
  post := fun _ rets => ⌜rets = []⌝ ∗ Shallow.interp (st0.writeOrigin oid ((st0.bytes oid).map upperByte))

theorem asciiUpperBuf_regionLift {st0 : MemState} {oid : OriginId} {base : BitVec 64} {n : Nat}
    (ho : st0.origins[oid]? = some (some ⟨.mut, ⟨base, n⟩⟩)) (hnw : base.toNat + n ≤ 2 ^ 64) (hnLt : n < 2 ^ 64) (hws : st0.WellSized) (args0 : List Val) :
    let post := (asciiUpperBufCallSpec st0 oid base n).post args0
    RegionLift arm64V4Arch .erased envCtx cfg asciiUpperBuf_raised ab post post onExit unitSpec
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4], exits := [] }
      (fun args w => args = [.int .w64 base, .int .w64 (BitVec.ofNat 64 n)] ∧ w.mem = st0) (fun _ _ _ => False) := by
  intro post; let RL := RegionLift arm64V4Arch .erased envCtx cfg asciiUpperBuf_raised ab post post onExit unitSpec
  let bs0 := st0.bytes oid; have hLen0 : bs0.length = n := hws oid _ ho; let blks : List BlockId := [0, 1, 2, 3, 4]
  let curBs (i : Nat) : Bytes := (bs0.take i).map upperByte ++ bs0.drop i
  have hCurWs : ∀ i ≤ n, (st0.writeOrigin oid (curBs i)).WellSized := fun i hi => wellSized_writeOrigin hws fun o ho' => by
    rw [ho] at ho'; cases ho'; simp only [curBs, List.length_append, List.length_map, List.length_take, List.length_drop, hLen0]; omega
  have hCurGet : ∀ i (hi : i < n), (curBs i)[i]? = some (bs0[i]'(hLen0 ▸ hi)) := fun i hi => by
    have hl : ((bs0.take i).map upperByte).length = i := by rw [List.length_map, List.length_take]; omega
    simp only [curBs, List.getElem?_append_right (Nat.le_of_eq hl), hl, Nat.sub_self, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (hLen0 ▸ hi)]
  have hFinal : curBs n = bs0.map upperByte := by simp only [curBs, ← hLen0, List.take_length, List.drop_length, List.append_nil]
  let inv3 : List Val → WorldState Unit → Prop := fun a w =>
    ∃ i < n, a = [.int .w64 (base + BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (n - i))] ∧ w.mem = st0.writeOrigin oid (curBs i)
  let inv2 (m : Nat) : List Val → WorldState Unit → Prop := fun a w =>
    ∃ i < n, n - i = m ∧ a = [.int .w64 (base + BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (n - i))] ∧ w.mem = st0.writeOrigin oid (curBs (i + 1))
  let inv4 (m : Nat) : List Val → WorldState Unit → Prop := fun a w =>
    ∃ (i : Nat) (hi : i < n), n - i = m ∧
      a = [.int .w64 (base + BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (n - i)), .int .w64 ((bs0[i]'(hLen0 ▸ hi)).zeroExtend 64)] ∧
      (0x61#8 ≤ bs0[i]'(hLen0 ▸ hi) ∧ bs0[i]'(hLen0 ▸ hi) ≤ 0x7a#8) ∧ w.mem = st0.writeOrigin oid (curBs i)
  let μ : List Val → WorldState Unit → Nat := fun a _ => match a with | [_, .int .w64 r] => r.toNat | _ => 0
  have hBlk1 : RL { entry := 1, bodyBlocks := blks, exits := [] } (fun a w => a = [] ∧ w.mem = st0.writeOrigin oid (bs0.map upperByte)) (fun _ _ _ => False) :=
    regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 1, bodyBlocks := blks, exits := [] }) (blk := V4Block.mk [] [] (.ret [])) rfl
      (by rintro _ _ w F ⟨rfl, hw⟩ _; rw [iw_unit, hw]; v4_step_pure; exact L.entails_trans drop_frame (L.pure_sepConj_intro_left rfl (L.entails_refl _)))
  have hBlk2 : ∀ m, RL { entry := 2, bodyBlocks := blks, exits := [3, 1] } (inv2 m)
      (fun b a w => (b = 3 ∧ inv3 a w ∧ μ a w < m) ∨ (b ∈ ([1] : List BlockId) ∧ b = 1 ∧ a = [] ∧ w.mem = st0.writeOrigin oid (bs0.map upperByte))) := fun m => by
    refine regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 2, bodyBlocks := blks, exits := [3, 1] })
      (blk := V4Block.mk [.int .w64, .int .w64] [.pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1], .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [5, 0]] (.condBr 2 1 [] 3 [0, 3])) rfl ?_
    rintro _ _ w F ⟨i, hi, hm, rfl, hw⟩ hExit; v4_step_pure
    by_cases hlast : n - i = 1
    · rw [hlast]; simp only [beq_self_eq_true, ↓reduceIte]
      exact hExit 1 [] w (by decide) (Or.inr ⟨by decide, rfl, rfl, by rw [hw, show i + 1 = n by omega, hFinal]⟩)
    · rw [beq_eq_false_iff_ne.mpr (bv_ofNat_ne (by omega) (by omega) hlast)]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) by bv_omega, bv_sub_one_ofNat (by omega) (by omega), show n - i - 1 = n - (i + 1) by omega]
      exact hExit 3 _ w (by decide) (Or.inl ⟨rfl, ⟨i + 1, by omega, rfl, hw⟩, by dsimp only [μ]; rw [bv_toNat_ofNat_lt (by omega)]; omega⟩)
  have hBlk4 : ∀ m, RL { entry := 4, bodyBlocks := blks, exits := [2] } (inv4 m) (fun b a w => b = 2 ∧ inv2 m a w) := fun m => by
    refine regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 4, bodyBlocks := blks, exits := [2] })
      (blk := V4Block.mk [.int .w64, .int .w64, .int .w64] [.pure (.trunc .w64 .w32) [0], .pure (.const .w32 0x20#32) [], .pure (.bin .sub .w32) [1, 0], .pure (.trunc .w32 .w8) [0], .store .w8 6 0] (.br 2 [6, 5])) rfl ?_
    rintro _ _ w F ⟨i, hi, hm, rfl, hlo, hw⟩ hExit; rw [iw_unit, hw]; v4_step_pure; let b := bs0[i]'(hLen0 ▸ hi)
    refine wpOp_store_w8_origin (writable_single ho hnw hi) (resolves_single ho hnw hi) (hCurWs i (by omega))
      (readSlice_single_eq _ oid i b (by simp [MemState.writeOrigin, hCurGet i hi, b])) (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]; rfl) ?_
    v4_step_pure
    have hNew : (st0.writeOrigin oid (curBs i)).writeSlice ⟨oid, i, 1⟩ [((b.zeroExtend 64).truncate 32 - 0x20#32).truncate 8] = st0.writeOrigin oid (curBs (i + 1)) := by
      dsimp only [curBs]; rw [show (((b.zeroExtend 64).truncate 32 - 0x20#32).truncate 8) = b - 0x20#8 by bv_omega,
        ← (by simp [upperByte, b, hlo] : upperByte b = b - 0x20#8), writeSlice_of_writeOrigin, list_step_replace (by rw [List.length_map, List.length_take]; omega),
        List.take_succ_eq_append_getElem (hLen0 ▸ hi), List.map_append, List.map_singleton, List.append_assoc]
    rw [hNew]; have hE := hExit 2 _ ⟨st0.writeOrigin oid (curBs (i + 1)), ()⟩ (by decide) ⟨rfl, i, hi, hm, rfl, rfl⟩; rwa [iw_unit] at hE
  have hBlk3 : ∀ m, RL { entry := 3, bodyBlocks := blks, exits := [2, 4] } (fun a w => inv3 a w ∧ μ a w = m)
      (fun b a w => (b = 2 ∧ inv2 m a w) ∨ (b = 4 ∧ inv4 m a w)) := fun m => by
    refine regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 3, bodyBlocks := blks, exits := [2, 4] })
      (blk := V4Block.mk [.int .w64, .int .w64] [.load .w8 1, .pure (.zext .w8 .w64) [0], .pure (.zext .w8 .w32) [1], .pure (.const .w32 0x61#32) [], .pure (.bin .sub .w32) [1, 0], .pure (.const .w32 0x19#32) [], .pure (.cmp .ugt .w32) [1, 0]] (.condBr 0 2 [8, 7] 4 [8, 7, 5])) rfl ?_
    rintro _ _ w F ⟨⟨i, hi, rfl, hw⟩, hm⟩ hExit
    have hmi : n - i = m := by dsimp only [μ] at hm; rwa [bv_toNat_ofNat_lt (by omega)] at hm
    rw [iw_unit, hw]; simp only [wpOps, arm64V4Arch_emitLeak_erased, arm64_empL]; let b := bs0[i]'(hLen0 ▸ hi)
    refine wpOp_load_w8_origin (s := ⟨oid, i, 1⟩) (o := ⟨.mut, ⟨base, n⟩⟩) ho (resolves_single ho hnw hi) (hCurWs i (by omega))
      (readSlice_single_eq _ oid i b (by simp [MemState.writeOrigin, hCurGet i hi, b])) ?_
    v4_step_pure; rw [upperByte_cond_iff]
    by_cases hlo : 0x61#8 ≤ b ∧ b ≤ 0x7a#8
    · simp only [decide_eq_true hlo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hE := hExit 4 _ ⟨st0.writeOrigin oid (curBs i), ()⟩ (by decide) (Or.inr ⟨rfl, i, hi, hmi, rfl, hlo, rfl⟩); rwa [iw_unit] at hE
    · simp only [decide_eq_false hlo, Bool.not_false, ↓reduceIte]
      have hSame : curBs i = curBs (i + 1) := by
        dsimp only [curBs]; rw [List.take_succ_eq_append_getElem (hLen0 ▸ hi), List.map_append, List.map_singleton,
          (by simp [upperByte, hlo] : upperByte b = b), List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons (hLen0 ▸ hi)]
      have hE := hExit 2 _ ⟨st0.writeOrigin oid (curBs i), ()⟩ (by decide) (Or.inl ⟨rfl, i, hi, hmi, rfl, by rw [hSame]⟩); rwa [iw_unit] at hE
  have hLoop : RL { entry := 3, bodyBlocks := blks, exits := [1] } inv3 (fun b a w => b = 1 ∧ a = [] ∧ w.mem = st0.writeOrigin oid (bs0.map upperByte)) :=
    regionLift_loop inv3 μ _ fun m => rl_seq2 (by decide) (hBlk3 m) (hBlk2 m) (rl_seq1 (hBlk4 m) (hBlk2 m))
  have hBlk0 : RL { entry := 0, bodyBlocks := blks, exits := [1, 3] } (fun a w => a = [.int .w64 base, .int .w64 (BitVec.ofNat 64 n)] ∧ w.mem = st0)
      (fun b a w => (b = 1 ∧ a = [] ∧ w.mem = st0.writeOrigin oid (bs0.map upperByte)) ∨ (b = 3 ∧ inv3 a w)) := by
    refine regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 0, bodyBlocks := blks, exits := [1, 3] })
      (blk := V4Block.mk [.int .w64, .int .w64] [.pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]] (.condBr 0 3 [3, 2] 1 [])) rfl ?_
    rintro _ _ w F ⟨rfl, hw⟩ hExit; v4_step_pure
    by_cases hz : n = 0
    · subst hz; have hnil : bs0 = [] := List.eq_nil_of_length_eq_zero hLen0; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hExit 1 [] w (by decide) (Or.inl ⟨rfl, rfl, by rw [hw, hnil, List.map_nil, ← hnil]; exact (writeOrigin_self_eq st0 oid).symm⟩)
    · rw [bne, beq_eq_false_iff_ne.mpr (bv_ofNat_ne hnLt (by decide) hz)]; simp only [Bool.not_false, ↓reduceIte]
      exact hExit 3 _ w (by decide) (Or.inr ⟨rfl, 0, by omega, by simp, by rw [hw]; exact (writeOrigin_self_eq st0 oid).symm⟩)
  exact rl_seq2 (by decide) hBlk0 hBlk1 (rl_seq1 hLoop hBlk1)

theorem asciiUpperBuf_abiCallOk_and_fnSpecAt {onExit0 : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat} {st0 : MemState} {oid : OriginId} {base : BitVec 64} {n : Nat}
    (ho : st0.origins[oid]? = some (some ⟨.mut, ⟨base, n⟩⟩)) (hnw : base.toNat + n ≤ 2 ^ 64) (hnLt : n < 2 ^ 64) (hws : st0.WellSized)
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg customKernel2PtrCallConv stackNeed asciiUpperBuf_l1) :
    let spec := asciiUpperBufCallSpec st0 oid base n
    AbiCallOk onExit0 entry ctx (V4CallSpec.toAbiSpec customKernel2PtrCallConv stackNeed spec) .sysv ∧
    (ctx ⊢ FnSpecAt onExit0 entry (V4CallSpec.toCallSpec (CallSig.c 2 0 stackNeed .sysv) spec)) :=
  lift_unit_region rfl (callConvToCallSig?_customKernel2Ptr stackNeed .sysv) (fun _ _ => calleeSavedPreserved_of_customKernel2PtrCallConv)
    (fun _ => rfl) hLower (fun a _ => asciiUpperBuf_regionLift ho hnw hnLt hws a)

/-! ## Section 2: `countDelims` (`RegionLift` + `Origins` → `AbiCallOk` & `FnSpecAt`) -/

@[expose] public def countDelimsCallSpec (st0 : MemState) (oid : OriginId) (base : BitVec 64) (n : Nat) : V4CallSpec SepProp where
  cc := ccIdAapcs64Default
  pre := fun args => ⌜args = [.int .w64 base, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗ Shallow.interp st0
  post := fun _ rets => ⌜rets = [.int .w64 (BitVec.ofNat 64 (countNl (st0.bytes oid)))]⌝ ∗ Shallow.interp st0

theorem countDelims_regionLift {st0 : MemState} {oid : OriginId} {dq : AtomSep.Dfrac} {base : BitVec 64} {n : Nat}
    (ho : st0.origins[oid]? = some (some ⟨.immut dq, ⟨base, n⟩⟩)) (hnw : base.toNat + n ≤ 2 ^ 64) (hnLt : n < 2 ^ 64) (hws : st0.WellSized) (args0 : List Val) :
    let post := (countDelimsCallSpec st0 oid base n).post args0
    RegionLift arm64V4Arch .erased envCtx cfg countDelims_raised ab post post onExit unitSpec
      { entry := 0, bodyBlocks := [0, 1, 2], exits := [] }
      (fun args w => args = [.int .w64 base, .int .w64 (BitVec.ofNat 64 n)] ∧ w.mem = st0) (fun _ _ _ => False) := by
  intro post; let RL := RegionLift arm64V4Arch .erased envCtx cfg countDelims_raised ab post post onExit unitSpec
  let bs0 := st0.bytes oid; have hLen0 : bs0.length = n := hws oid _ ho; let blks : List BlockId := [0, 1, 2]
  let inv1 : List Val → WorldState Unit → Prop := fun a w =>
    ∃ i < n, a = [.int .w64 (base + BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (n - i)), .int .w64 (BitVec.ofNat 64 (countNl (bs0.take i)))] ∧ w.mem = st0
  let μ : List Val → WorldState Unit → Nat := fun a _ => match a with | [_, .int .w64 r, _] => r.toNat | _ => 0
  have hBlk2 : RL { entry := 2, bodyBlocks := blks, exits := [] } (fun a w => a = [.int .w64 (BitVec.ofNat 64 (countNl bs0))] ∧ w.mem = st0) (fun _ _ _ => False) :=
    regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 2, bodyBlocks := blks, exits := [] })
      (blk := V4Block.mk [.int .w64] [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1]] (.ret [0])) rfl
      (by rintro _ _ w F ⟨rfl, hw⟩ _; rw [iw_unit, hw]; v4_step_pure; rw [BitVec.zero_or]; exact L.entails_trans drop_frame (L.pure_sepConj_intro_left rfl (L.entails_refl _)))
  have hLoop : RL { entry := 1, bodyBlocks := blks, exits := [2] } inv1 (fun b a w => b = 2 ∧ a = [.int .w64 (BitVec.ofNat 64 (countNl bs0))] ∧ w.mem = st0) := by
    refine regionLift_loop inv1 μ _ (fun m => regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 1, bodyBlocks := blks, exits := [1, 2] })
      (blk := V4Block.mk [.int .w64, .int .w64, .int .w64] [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [3, 0], .load .w8 4, .pure (.zext .w8 .w32) [0], .pure (.const .w32 0x0a#32) [], .pure (.cmp .ne .w32) [1, 0], .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [7, 0], .pure (.select (.int .w64)) [2, 8, 0], .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [11, 0], .pure (.cmp .ne .w64) [12, 1]] (.condBr 0 1 [10, 1, 3] 2 [3])) rfl ?_)
    rintro _ _ w F ⟨⟨i, hi, rfl, hw⟩, hm⟩ hExit
    have hmi : n - i = m := by dsimp only [μ] at hm; rwa [bv_toNat_ofNat_lt (by omega)] at hm
    rw [iw_unit, hw]; v4_step_pure; let b := bs0[i]'(hLen0 ▸ hi)
    refine wpOp_load_w8_origin (s := ⟨oid, i, 1⟩) (o := ⟨.immut dq, ⟨base, n⟩⟩) ho (resolves_single ho hnw hi) hws (readSlice_single_eq st0 oid i b (List.getElem?_eq_getElem (hLen0 ▸ hi))) ?_
    v4_step_pure
    rw [show (if (b.zeroExtend 32 != 10#32) = true then Val.int .w64 (BitVec.ofNat 64 (countNl (bs0.take i))) else Val.int .w64 (BitVec.ofNat 64 (countNl (bs0.take i)) + 1#64)) =
        Val.int .w64 (BitVec.ofNat 64 (countNl (bs0.take (i + 1)))) by rw [countNl_take_succ bs0 i (hLen0 ▸ hi), ← select_nl_step b (countNl (bs0.take i))]; split <;> rfl]
    by_cases hlast : n - i = 1
    · rw [hlast]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rw [show bs0.take (i + 1) = bs0 by rw [show i + 1 = n by omega, ← hLen0, List.take_length]]
      have hE := hExit 2 _ ⟨st0, ()⟩ (by decide) (Or.inr ⟨by decide, rfl, rfl, rfl⟩); rwa [iw_unit] at hE
    · rw [bne, beq_eq_false_iff_ne.mpr (bv_ofNat_ne (by omega) (by omega) hlast)]; simp only [Bool.not_false, ↓reduceIte]
      rw [show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) by bv_omega, bv_sub_one_ofNat (by omega) (by omega), show n - i - 1 = n - (i + 1) by omega]
      have hE := hExit 1 _ ⟨st0, ()⟩ (by decide) (Or.inl ⟨rfl, ⟨i + 1, by omega, rfl, rfl⟩, by dsimp only [μ]; rw [bv_toNat_ofNat_lt (by omega)]; omega⟩); rwa [iw_unit] at hE
  have hBlk0 : RL { entry := 0, bodyBlocks := blks, exits := [2, 1] } (fun a w => a = [.int .w64 base, .int .w64 (BitVec.ofNat 64 n)] ∧ w.mem = st0)
      (fun b a w => (b = 2 ∧ a = [.int .w64 (BitVec.ofNat 64 (countNl bs0))] ∧ w.mem = st0) ∨ (b = 1 ∧ inv1 a w)) := by
    refine regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 0, bodyBlocks := blks, exits := [2, 1] })
      (blk := V4Block.mk [.int .w64, .int .w64] [.pure (.const .w64 0#64) [], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0]] (.condBr 0 2 [2] 1 [4, 3, 2])) rfl ?_
    rintro _ _ w F ⟨rfl, hw⟩ hExit; v4_step_pure
    by_cases hz : n = 0
    · subst hz; have hnil : bs0 = [] := List.eq_nil_of_length_eq_zero hLen0; simp only [beq_self_eq_true, ↓reduceIte]
      exact hExit 2 _ w (by decide) (Or.inl ⟨rfl, by rw [hnil]; rfl, hw⟩)
    · rw [beq_eq_false_iff_ne.mpr (bv_ofNat_ne hnLt (by decide) hz)]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hExit 1 _ w (by decide) (Or.inr ⟨rfl, 0, by omega, by simp [countNl], hw⟩)
  exact rl_seq2 (by decide) hBlk0 hBlk2 (rl_seq1 hLoop hBlk2)

theorem countDelims_abiCallOk_and_fnSpecAt {onExit0 : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat} {st0 : MemState} {oid : OriginId} {dq : AtomSep.Dfrac} {base : BitVec 64} {n : Nat}
    (ho : st0.origins[oid]? = some (some ⟨.immut dq, ⟨base, n⟩⟩)) (hnw : base.toNat + n ≤ 2 ^ 64) (hnLt : n < 2 ^ 64) (hws : st0.WellSized)
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg aapcs64Default stackNeed countDelims_l1) :
    let spec := countDelimsCallSpec st0 oid base n
    AbiCallOk onExit0 entry ctx (V4CallSpec.toAbiSpec aapcs64Default stackNeed spec) .sysv ∧
    (ctx ⊢ FnSpecAt onExit0 entry (V4CallSpec.toCallSpec (CallSig.c 2 1 stackNeed .sysv) spec)) :=
  lift_unit_region rfl (callConvToCallSig?_aapcs64Default stackNeed .sysv) (fun _ _ => calleeSavedPreserved_of_aapcs64Default)
    (fun _ => rfl) hLower (fun a _ => countDelims_regionLift ho hnw hnLt hws a)

/-! ## Section 3: `byteCopy` (Forward & Backward Paths, Two `Origins` → `AbiCallOk` & `FnSpecAt`) -/

@[expose] public def byteCopyCallSpec (st0 : MemState) (dstOid srcOid : OriginId) (dstBase srcBase : BitVec 64) (n : Nat) : V4CallSpec SepProp where
  cc := ccIdCustomKernel3Ptr
  pre := fun args => ⌜args = [.int .w64 dstBase, .int .w64 srcBase, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗ Shallow.interp st0
  post := fun _ rets => ⌜rets = []⌝ ∗ Shallow.interp (st0.writeOrigin dstOid (st0.bytes srcOid))

theorem byteCopy_regionLift {st0 : MemState} {dstOid srcOid : OriginId} {dq : AtomSep.Dfrac} {dstBase srcBase : BitVec 64} {n : Nat}
    (hNe : dstOid ≠ srcOid) (hoD : st0.origins[dstOid]? = some (some ⟨.mut, ⟨dstBase, n⟩⟩))
    (hoS : st0.origins[srcOid]? = some (some ⟨.immut dq, ⟨srcBase, n⟩⟩))
    (hnwD : dstBase.toNat + n ≤ 2 ^ 64) (hnwS : srcBase.toNat + n ≤ 2 ^ 64) (hnLt : n < 2 ^ 64) (hws : st0.WellSized) (args0 : List Val) :
    let post := (byteCopyCallSpec st0 dstOid srcOid dstBase srcBase n).post args0
    RegionLift arm64V4Arch .erased envCtx cfg byteCopy_raised ab post post onExit unitSpec
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8], exits := [] }
      (fun a w => a = [.int .w64 dstBase, .int .w64 srcBase, .int .w64 (BitVec.ofNat 64 n)] ∧ w.mem = st0) (fun _ _ _ => False) := by
  intro post; let RL := RegionLift arm64V4Arch .erased envCtx cfg byteCopy_raised ab post post onExit unitSpec
  let dst0 := st0.bytes dstOid; let src0 := st0.bytes srcOid; let blks : List BlockId := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  have hLenD : dst0.length = n := hws dstOid _ hoD; have hLenS : src0.length = n := hws srcOid _ hoS
  let curF (i : Nat) : Bytes := src0.take i ++ dst0.drop i; let curB (k : Nat) : Bytes := dst0.take k ++ src0.drop k
  have hWsD : ∀ bs, bs.length = n → (st0.writeOrigin dstOid bs).WellSized := fun bs hlen =>
    wellSized_writeOrigin hws fun o ho' => by rw [hoD] at ho'; cases ho'; exact hlen
  have hReadS : ∀ bs i (hi : i < n), (st0.writeOrigin dstOid bs).readSlice ⟨srcOid, i, 1⟩ = [src0[i]'(hLenS ▸ hi)] :=
    fun bs i hi => readSlice_single_eq _ srcOid i _ (by simp [MemState.writeOrigin, hNe.symm, List.getElem?_eq_getElem (hLenS ▸ hi), src0])
  have hReadD : ∀ bs i (hi : i < bs.length), (st0.writeOrigin dstOid bs).readSlice ⟨dstOid, i, 1⟩ = [bs[i]] :=
    fun bs i hi => readSlice_single_eq _ dstOid i _ (by simp [MemState.writeOrigin, List.getElem?_eq_getElem hi])
  let entryP : List Val → WorldState Unit → Prop := fun a w => a = [.int .w64 dstBase, .int .w64 srcBase, .int .w64 (BitVec.ofNat 64 n)] ∧ w.mem = st0
  let doneP : List Val → WorldState Unit → Prop := fun a w => a = [] ∧ w.mem = st0.writeOrigin dstOid src0
  let invF : List Val → WorldState Unit → Prop := fun a w =>
    ∃ i < n, a = [.int .w64 (srcBase + BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 (n - i)), .int .w64 (dstBase + BitVec.ofNat 64 i)] ∧ w.mem = st0.writeOrigin dstOid (curF i)
  let invB : List Val → WorldState Unit → Prop := fun a w =>
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ a = [.int .w64 (BitVec.ofNat 64 k), .int .w64 (srcBase - 1#64), .int .w64 (dstBase - 1#64)] ∧ w.mem = st0.writeOrigin dstOid (curB k)
  let μF : List Val → WorldState Unit → Nat := fun a _ => match a with | [_, .int .w64 r, _] => r.toNat | _ => 0
  let μB : List Val → WorldState Unit → Nat := fun a _ => match a with | [.int .w64 r, _, _] => r.toNat | _ => 0
  have hDone8 : RL { entry := 8, bodyBlocks := blks, exits := [] } doneP (fun _ _ _ => False) :=
    regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 8, bodyBlocks := blks, exits := [] }) (blk := V4Block.mk [] [] (.ret [])) rfl
      (by rintro _ _ w F ⟨rfl, hw⟩ _; rw [iw_unit, hw]; v4_step_pure; exact L.entails_trans drop_frame (L.pure_sepConj_intro_left rfl (L.entails_refl _)))
  have hDone4 : RL { entry := 4, bodyBlocks := blks, exits := [] } doneP (fun _ _ _ => False) :=
    rl_seq1 (regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 4, bodyBlocks := blks, exits := [8] })
      (blk := V4Block.mk [] [] (.br 8 [])) rfl (by rintro _ _ w F ⟨rfl, hw⟩ hE; v4_step_pure; exact hE 8 [] w (by decide) ⟨rfl, rfl, hw⟩)) hDone8
  have mkGuard : ∀ b0 bNext, byteCopy_raised.blocks[b0]? = some (V4Block.mk [.int .w64, .int .w64, .int .w64]
      [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]] (.condBr 0 8 [] bNext [4, 3, 2])) →
      RL { entry := b0, bodyBlocks := blks, exits := [8, bNext] } entryP (fun b a w => (b = 8 ∧ doneP a w) ∨ (b = bNext ∧ n ≠ 0 ∧ entryP a w)) := fun b0 bNext hB => by
    refine regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := b0, bodyBlocks := blks, exits := [8, bNext] }) hB ?_
    rintro _ _ w F ⟨rfl, hw⟩ hE; v4_step_pure
    by_cases hz : n = 0
    · subst hz; simp only [beq_self_eq_true, ↓reduceIte]
      have hD0 : dst0 = [] := List.eq_nil_of_length_eq_zero hLenD; have hS0 : src0 = [] := List.eq_nil_of_length_eq_zero hLenS
      exact hE 8 [] w List.mem_cons_self (Or.inl ⟨rfl, rfl, by rw [hw, hS0, ← hD0]; exact (writeOrigin_self_eq st0 dstOid).symm⟩)
    · rw [beq_eq_false_iff_ne.mpr (bv_ofNat_ne hnLt (by decide) hz)]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hE bNext _ w (by simp) (Or.inr ⟨rfl, hz, rfl, hw⟩)
  have hLoopF : RL { entry := 7, bodyBlocks := blks, exits := [8] } invF (fun b a w => b = 8 ∧ doneP a w) := by
    refine regionLift_loop invF μF _ (fun m => regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 7, bodyBlocks := blks, exits := [7, 8] })
      (blk := V4Block.mk [.int .w64, .int .w64, .int .w64] [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [3, 0], .load .w8 4, .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [5, 0], .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [6, 0], .store .w8 7 4, .pure (.cmp .ne .w64) [8, 3]] (.condBr 0 7 [6, 3, 1] 8 [])) rfl ?_)
    rintro _ _ w F ⟨⟨i, hi, rfl, hw⟩, hm⟩ hExit
    have hmi : n - i = m := by dsimp only [μF] at hm; rwa [bv_toNat_ofNat_lt (by omega)] at hm
    have hFLen : (curF i).length = n := by simp only [curF, List.length_append, List.length_take, List.length_drop, hLenS, hLenD]; omega
    rw [iw_unit, hw]; v4_step_pure
    refine wpOp_load_w8_origin (s := ⟨srcOid, i, 1⟩) (o := ⟨.immut dq, ⟨srcBase, n⟩⟩) hoS (resolves_single hoS hnwS hi) (hWsD _ hFLen) (hReadS _ i hi) ?_
    v4_step_pure
    refine wpOp_store_w8_origin (writable_single hoD hnwD hi) (resolves_single hoD hnwD hi) (hWsD _ hFLen) (hReadD _ i (by omega))
      (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; rfl) ?_
    v4_step_pure
    rw [show (st0.writeOrigin dstOid (curF i)).writeSlice ⟨dstOid, i, 1⟩ [src0[i]'(hLenS ▸ hi)] = st0.writeOrigin dstOid (curF (i + 1)) by
      dsimp only [curF]; rw [writeSlice_of_writeOrigin, list_step_replace (by rw [List.length_take]; omega), List.take_succ_eq_append_getElem (hLenS ▸ hi)]]
    by_cases hlast : n - i = 1
    · rw [hlast]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [show curF (i + 1) = src0 by dsimp only [curF]; rw [show i + 1 = n by omega, ← hLenS, List.take_length, show src0.length = dst0.length by omega, List.drop_length, List.append_nil]]
      have hE := hExit 8 [] ⟨st0.writeOrigin dstOid src0, ()⟩ (by decide) (Or.inr ⟨by decide, rfl, rfl, rfl⟩); rwa [iw_unit] at hE
    · rw [bne, beq_eq_false_iff_ne.mpr (bv_ofNat_ne (by omega) (by omega) hlast)]; simp only [Bool.not_false, ↓reduceIte]
      rw [show srcBase + BitVec.ofNat 64 i + 1#64 = srcBase + BitVec.ofNat 64 (i + 1) by bv_omega, show dstBase + BitVec.ofNat 64 i + 1#64 = dstBase + BitVec.ofNat 64 (i + 1) by bv_omega,
          bv_sub_one_ofNat (by omega) (by omega), show n - i - 1 = n - (i + 1) by omega]
      have hE := hExit 7 _ ⟨st0.writeOrigin dstOid (curF (i + 1)), ()⟩ (by decide) (Or.inl ⟨rfl, ⟨i + 1, by omega, rfl, rfl⟩, by dsimp only [μF]; rw [bv_toNat_ofNat_lt (by omega)]; omega⟩); rwa [iw_unit] at hE
  have hLoopB : RL { entry := 3, bodyBlocks := blks, exits := [4] } invB (fun b a w => b = 4 ∧ doneP a w) := by
    refine regionLift_loop invB μB _ (fun m => regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 3, bodyBlocks := blks, exits := [3, 4] })
      (blk := V4Block.mk [.int .w64, .int .w64, .int .w64] [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 3], .pure (.bin .add .w64) [3, 4], .load .w8 0, .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [7, 0], .pure (.bin .add .w64) [6, 4], .store .w8 0 3, .pure (.cmp .ne .w64) [9, 2]] (.condBr 0 3 [2, 9, 8] 4 [])) rfl ?_)
    rintro _ _ w F ⟨⟨k, hk1, hkn, rfl, hw⟩, hm⟩ hExit
    have hmk : k = m := by dsimp only [μB] at hm; rwa [bv_toNat_ofNat_lt (by omega)] at hm
    have hBLen : (curB k).length = n := by simp only [curB, List.length_append, List.length_take, List.length_drop, hLenS, hLenD]; omega
    rw [iw_unit, hw]; v4_step_pure; rw [BitVec.zero_or, bv_sub1_add (by omega) (by omega)]
    refine wpOp_load_w8_origin (s := ⟨srcOid, k - 1, 1⟩) (o := ⟨.immut dq, ⟨srcBase, n⟩⟩) hoS (resolves_single hoS hnwS (by dsimp; omega)) (hWsD _ hBLen) (hReadS _ (k - 1) (by omega)) ?_
    v4_step_pure; rw [bv_sub1_add (by omega) (by omega)]
    refine wpOp_store_w8_origin (writable_single hoD hnwD (by omega)) (resolves_single hoD hnwD (by dsimp; omega)) (hWsD _ hBLen)
      (hReadD _ (k - 1) (by rw [hBLen]; omega)) (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; rfl) ?_
    v4_step_pure
    rw [show (st0.writeOrigin dstOid (curB k)).writeSlice ⟨dstOid, k - 1, 1⟩ [src0[k - 1]'(by rw [hLenS]; omega)] = st0.writeOrigin dstOid (curB (k - 1)) by
      dsimp only [curB]; rw [writeSlice_of_writeOrigin, show k - 1 + 1 = k by omega, list_bwd_step hk1 (by omega) (by omega)]]
    by_cases hlast : k = 1
    · rw [hlast]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rw [show curB 0 = src0 by simp only [curB, List.take_zero, List.drop_zero, List.nil_append]]
      have hE := hExit 4 [] ⟨st0.writeOrigin dstOid src0, ()⟩ (by decide) (Or.inr ⟨by decide, rfl, rfl, rfl⟩); rwa [iw_unit] at hE
    · rw [bne, beq_eq_false_iff_ne.mpr (bv_ofNat_ne (by omega) (by omega) hlast)]; simp only [Bool.not_false, ↓reduceIte]; rw [bv_sub_one_ofNat (by omega) (by omega)]
      have hE := hExit 3 _ ⟨st0.writeOrigin dstOid (curB (k - 1)), ()⟩ (by decide) (Or.inl ⟨rfl, ⟨k - 1, by omega, by omega, rfl, rfl⟩, by dsimp only [μB]; rw [bv_toNat_ofNat_lt (by omega)]; omega⟩); rwa [iw_unit] at hE
  have hBlk6 : RL { entry := 6, bodyBlocks := blks, exits := [7] } (fun a w => n ≠ 0 ∧ entryP a w) (fun b a w => b = 7 ∧ invF a w) :=
    regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 6, bodyBlocks := blks, exits := [7] })
      (blk := V4Block.mk [.int .w64, .int .w64, .int .w64] [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 3]] (.br 7 [3, 2, 0])) rfl
      (by rintro _ _ w F ⟨hnz, rfl, hw⟩ hE; v4_step_pure; rw [BitVec.zero_or]; exact hE 7 _ w (by decide) ⟨rfl, 0, by omega, by simp, by rw [hw]; exact (writeOrigin_self_eq st0 dstOid).symm⟩)
  have hBlk2 : RL { entry := 2, bodyBlocks := blks, exits := [3] } (fun a w => n ≠ 0 ∧ entryP a w) (fun b a w => b = 3 ∧ invB a w) :=
    regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 2, bodyBlocks := blks, exits := [3] })
      (blk := V4Block.mk [.int .w64, .int .w64, .int .w64] [.pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [2, 0], .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [5, 0]] (.br 3 [4, 2, 0])) rfl
      (by rintro _ _ w F ⟨hnz, rfl, hw⟩ hE; v4_step_pure
          have hCurN : curB n = dst0 := by dsimp only [curB]; rw [← hLenD, List.take_length, show dst0.length = src0.length by omega, List.drop_length, List.append_nil]
          exact hE 3 _ w (by decide) ⟨rfl, n, by omega, Nat.le_refl n, rfl, by rw [hCurN, hw]; exact (writeOrigin_self_eq st0 dstOid).symm⟩)
  have hBlk0 : RL { entry := 0, bodyBlocks := blks, exits := [5, 1] } entryP (fun b a w => (b = 5 ∧ entryP a w) ∨ (b = 1 ∧ entryP a w)) :=
    regionLift_single_block (A := arm64V4Arch) (lm := .erased) (rv := { entry := 0, bodyBlocks := blks, exits := [5, 1] })
      (blk := V4Block.mk [.int .w64, .int .w64, .int .w64] [.pure (.cmp .ule .w64) [2, 1]] (.condBr 0 5 [3, 2, 1] 1 [3, 2, 1])) rfl
      (by rintro _ _ w F ⟨rfl, hw⟩ hE; v4_step_pure; split <;> first | exact hE 5 _ w (by decide) (Or.inl ⟨rfl, rfl, hw⟩) | exact hE 1 _ w (by decide) (Or.inr ⟨rfl, rfl, hw⟩))
  exact rl_seq2 (by decide) hBlk0 (rl_seq2 (by decide) (mkGuard 5 6 rfl) hDone8 (rl_seq1 hBlk6 (rl_seq1 hLoopF hDone8)))
    (rl_seq2 (by decide) (mkGuard 1 2 rfl) hDone8 (rl_seq1 hBlk2 (rl_seq1 hLoopB hDone4)))

theorem byteCopy_abiCallOk_and_fnSpecAt {onExit0 : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat}
    {st0 : MemState} {dstOid srcOid : OriginId} {dq : AtomSep.Dfrac} {dstBase srcBase : BitVec 64} {n : Nat}
    (hNe : dstOid ≠ srcOid) (hoD : st0.origins[dstOid]? = some (some ⟨.mut, ⟨dstBase, n⟩⟩)) (hoS : st0.origins[srcOid]? = some (some ⟨.immut dq, ⟨srcBase, n⟩⟩))
    (hnwD : dstBase.toNat + n ≤ 2 ^ 64) (hnwS : srcBase.toNat + n ≤ 2 ^ 64) (hnLt : n < 2 ^ 64) (hws : st0.WellSized)
    (hLower : Arm64FnLowerSound entry ctx envCtx cfg customKernel3PtrCallConv stackNeed byteCopy_l1) :
    let spec := byteCopyCallSpec st0 dstOid srcOid dstBase srcBase n
    AbiCallOk onExit0 entry ctx (V4CallSpec.toAbiSpec customKernel3PtrCallConv stackNeed spec) .sysv ∧
    (ctx ⊢ FnSpecAt onExit0 entry (V4CallSpec.toCallSpec (CallSig.c 3 0 stackNeed .sysv) spec)) :=
  lift_unit_region rfl (callConvToCallSig?_customKernel3Ptr stackNeed .sysv) (fun _ _ => calleeSavedPreserved_of_customKernel3PtrCallConv)
    (fun _ => rfl) hLower (fun a _ => byteCopy_regionLift hNe hoD hoS hnwD hnwS hnLt hws a)

end V4Helpers

/-! ## Section 4: Composed 2-Call Caller (`upperThenCount`, 3-Origin `Origins` + `v4_call_with`/`v4_frame`/`v4_origin_rw`) -/

@[expose] public def symAsciiUpperBuf : SymId := 1
@[expose] public def symCountDelims : SymId := 2
@[expose] public def upperThenCount_v4 : V4Fn where
  cc := ccIdAapcs64Default; entry := 0; allocas := []
  blocks := [V4Block.mk [.int .w64, .int .w64] [.call symAsciiUpperBuf ccIdCustomKernel2Ptr [1, 0], .call symCountDelims ccIdAapcs64Default [1, 0]] (.ret [0])]

public theorem upperThenCount_v4_wf : upperThenCount_v4.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true := by decide

@[expose] public def upperThenCountMem (bufBase frameBase extraBase : BitVec 64) (bufBs frameBs extraBs : Bytes) : MemState where
  origins := [some ⟨.mut, ⟨bufBase, bufBs.length⟩⟩, some ⟨.mut, ⟨frameBase, frameBs.length⟩⟩, some ⟨.immut .discarded, ⟨extraBase, extraBs.length⟩⟩]
  bytes := fun | 0 => bufBs | 1 => frameBs | 2 => extraBs | _ => []
@[expose] public def upperBufSummary : CallSummary AsmCore.RegWidth where
  params := [true]; pre := fun _ _ ins => ins.length = 1; post := fun _ _ ins rets outs fresh => rets = [] ∧ outs = [(ins[0]!).map upperByte] ∧ fresh = []
@[expose] public def countNlSummary : CallSummary AsmCore.RegWidth where
  params := [false]; pre := fun _ _ ins => ins.length = 1; post := fun _ _ ins rets outs fresh => rets = [.int .w64 (BitVec.ofNat 64 (countNl (ins[0]!)))] ∧ outs = [[]] ∧ fresh = []
@[expose] public def upperThenCountEnv (symAddr : SymId → BitVec 64) (bufBase frameBase extraBase : BitVec 64) (bufBs frameBs extraBs : Bytes) : Arm64EnvCtx :=
  let st0 := upperThenCountMem bufBase frameBase extraBase bufBs frameBs extraBs; let σ : List Slice := [⟨0, 0, bufBs.length⟩]
  ((Arm64EnvCtx.empty symAddr).withCall symAsciiUpperBuf ccIdCustomKernel2Ptr (V4CallSpec.ofShallowSummaryAt ccIdCustomKernel2Ptr upperBufSummary st0 σ)).withCall
    symCountDelims ccIdAapcs64Default (V4CallSpec.ofShallowSummaryAt ccIdAapcs64Default countNlSummary (st0.applyCall [true] σ [bufBs.map upperByte] [] []) σ)
@[expose] public def upperThenCountSpec (bufBase frameBase extraBase : BitVec 64) (bufBs frameBs extraBs : Bytes) : V4CallSpec SepProp :=
  let st0 := upperThenCountMem bufBase frameBase extraBase bufBs frameBs extraBs
  let st2 := (st0.applyCall [true] [⟨0, 0, bufBs.length⟩] [bufBs.map upperByte] [] []).applyCall [false] [⟨0, 0, bufBs.length⟩] [[]] [] []
  { cc := ccIdAapcs64Default
    pre := fun args => ⌜args = [.int .w64 bufBase, .int .w64 (BitVec.ofNat 64 bufBs.length)]⌝ ∗ Shallow.interp st0
    post := fun _ rets => ⌜rets = [.int .w64 (BitVec.ofNat 64 (countNl bufBs))] ∧
      st2.readSlice ⟨0, 0, bufBs.length⟩ = bufBs.map upperByte ∧ st2.readOrigin 1 = frameBs ∧ st2.readOrigin 2 = extraBs⌝ ∗ Shallow.interp st2 }

/-- Untouched origins 1 & 2 frame by `rfl` across stacked `upperBuf` and `countNl` calls. -/
public theorem upperThenCount_untouched_frame_rfl (bufBase frameBase extraBase : BitVec 64) (bufBs frameBs extraBs : Bytes) :
    let st0 := upperThenCountMem bufBase frameBase extraBase bufBs frameBs extraBs
    let st2 := (st0.applyCall [true] [⟨0, 0, bufBs.length⟩] [bufBs.map upperByte] [] []).applyCall [false] [⟨0, 0, bufBs.length⟩] [[]] [] []
    st2.readOrigin 1 = frameBs ∧ st2.readOrigin 2 = extraBs := ⟨rfl, rfl⟩

private theorem elim_summary_post {ccId : CallConvId} {S : CallSummary AsmCore.RegWidth} {st : MemState} {σ : List Slice} {args rets : List Val} {F Q : SepProp}
    (h : ∀ outs fresh, S.post args (sliceExtents st.origins σ) (σ.map st.readSlice) rets outs fresh → (Shallow.interp (st.applyCall S.params σ outs S.consumed fresh) ∗ F) ⊢ Q) :
    ((V4CallSpec.ofShallowSummaryAt ccId S st σ).post args rets ∗ F) ⊢ Q := by
  dsimp only [V4CallSpec.ofShallowSummaryAt]
  change L.Entails (L.sepConj (L.sepExistsT _) F) _; rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro outs
  change L.Entails (L.sepConj (L.sepExistsT _) F) _; rw [L.sepExistsT_sepConj_left]; apply L.sepExistsT_elim; intro fresh
  change L.Entails (L.sepConj (L.sepConj (L.pure _) _) F) _; rw [L.sepConj_assoc]; exact L.pure_sepConj_elim_left (h outs fresh)

public theorem upperThenCount_wp_erased (symAddr : SymId → BitVec 64) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop)
    (bufBase frameBase extraBase : BitVec 64) (bufBs frameBs extraBs : Bytes) (hNoWrap : bufBase.toNat + bufBs.length ≤ 2 ^ 64) (F : SepProp) :
    let st0 := upperThenCountMem bufBase frameBase extraBase bufBs frameBs extraBs
    let spec := upperThenCountSpec bufBase frameBase extraBase bufBs frameBs extraBs
    (Shallow.interp st0 ∗ F) ⊢ wpFn arm64V4Arch .erased (upperThenCountEnv symAddr bufBase frameBase extraBase bufBs frameBs extraBs) cfg upperThenCount_v4 ab
      (fun rets => spec.post [.int .w64 bufBase, .int .w64 (BitVec.ofNat 64 bufBs.length)] rets ∗ F)
      (fun _ => AtomSep.pure False) onExit [.int .w64 bufBase, .int .w64 (BitVec.ofNat 64 bufBs.length)] := by
  intro st0 spec; let σ : List Slice := [⟨0, 0, bufBs.length⟩]; let st1 := st0.applyCall [true] σ [bufBs.map upperByte] [] []
  let st2 := st1.applyCall [false] σ [[]] [] []
  let spec1 := V4CallSpec.ofShallowSummaryAt ccIdCustomKernel2Ptr upperBufSummary st0 σ
  let spec2 := V4CallSpec.ofShallowSummaryAt ccIdAapcs64Default countNlSummary st1 σ
  let envCtx := upperThenCountEnv symAddr bufBase frameBase extraBase bufBs frameBs extraBs
  have hCall1 : arm64V4Arch.hasCall envCtx symAsciiUpperBuf ccIdCustomKernel2Ptr spec1 := Arm64EnvCtx.withCall_hasCall_prev (Arm64EnvCtx.withCall_hasCall_self _ _ _ _)
  have hCall2 : arm64V4Arch.hasCall envCtx symCountDelims ccIdAapcs64Default spec2 := Arm64EnvCtx.withCall_hasCall_self _ _ _ _
  have hInst1 : InstOk st0 upperBufSummary σ := InstOk.of_params1_mut rfl rfl ⟨⟨.mut, ⟨bufBase, bufBs.length⟩⟩, rfl, rfl, hNoWrap, by dsimp; omega⟩
  have hInst2 : InstOk st1 countNlSummary σ := by v4_call_with
  have hRd0 : st0.readSlice ⟨0, 0, bufBs.length⟩ = bufBs := by simp [st0, upperThenCountMem, MemState.readSlice]
  have hRd1 : st1.readSlice ⟨0, 0, bufBs.length⟩ = bufBs.map upperByte := by
    change (st0.writeSlice ⟨0, 0, bufBs.length⟩ (bufBs.map upperByte)).readSlice ⟨0, 0, bufBs.length⟩ = _
    exact readSlice_writeSlice_eq st0 (by simp) (by simp [st0, upperThenCountMem])
  apply L.sepForallT_intro; intro fuel; cases fuel with
  | zero => exact L.affine_elim _
  | succ fuel =>
    change (Shallow.interp st0 ∗ F) ⊢ (AtomSep.emp ∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      [.call symAsciiUpperBuf ccIdCustomKernel2Ptr [1, 0], .call symCountDelims ccIdAapcs64Default [1, 0]]
      [.int .w64 (BitVec.ofNat 64 bufBs.length), .int .w64 bufBase] fun env' => wpTerm arm64V4Arch .erased envCtx 0 _ _ _ (.ret [0]) env')
    rw [AtomSep.emp_sepConj]; change arm64V4Arch.logic.Entails _ _
    v4_call_with hCall1 with F
    · dsimp only [spec1, V4CallSpec.ofShallowSummaryAt]; exact L.sepConj_mono_left F (L.pure_sepConj_intro_left ⟨hInst1, rfl⟩ (L.entails_refl _))
    · intro rets1; apply elim_summary_post; rintro outs1 fresh1 ⟨rfl, rfl, rfl⟩
      rw [show [((σ.map st0.readSlice)[0]!).map upperByte] = [bufBs.map upperByte] by simp [σ, hRd0]]; change arm64V4Arch.logic.Entails _ _
      v4_call_with hCall2 with F
      · dsimp only [spec2, V4CallSpec.ofShallowSummaryAt]; exact L.sepConj_mono_left F (L.pure_sepConj_intro_left ⟨hInst2, rfl⟩ (L.entails_refl _))
      · intro rets2; apply elim_summary_post; rintro outs2 fresh2 ⟨rfl, rfl, rfl⟩
        rw [show countNl ((σ.map st1.readSlice)[0]!) = countNl bufBs by simp [σ, hRd1, countNl_map_upperByte]]
        change (Shallow.interp st2 ∗ F) ⊢ ((⌜_⌝ ∗ Shallow.interp st2) ∗ F); rw [AtomSep.sepConj_assoc]
        v4_origin_rw; exact L.pure_sepConj_intro_left ⟨rfl, hRd1, rfl, rfl⟩ (by v4_frame)

public theorem upperThenCount_abiCallOk_and_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {symAddr : SymId → BitVec 64} {cfg : Arm64CallCfg} {stackNeed : Nat}
    (bufBase frameBase extraBase : BitVec 64) (bufBs frameBs extraBs : Bytes) (hNoWrap : bufBase.toNat + bufBs.length ≤ 2 ^ 64)
    (hLower : Arm64FnLowerSound entry ctx (upperThenCountEnv symAddr bufBase frameBase extraBase bufBs frameBs extraBs) cfg aapcs64Default stackNeed upperThenCount_v4) :
    let fnSpec := upperThenCountSpec bufBase frameBase extraBase bufBs frameBs extraBs
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec aapcs64Default stackNeed fnSpec) .sysv ∧
    (ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 2 1 stackNeed .sysv) fnSpec)) := by
  intro fnSpec; let envCtx := upperThenCountEnv symAddr bufBase frameBase extraBase bufBs frameBs extraBs
  have hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64), fnSpec.pre args ⊢
      wpFn arm64V4Arch .erased envCtx cfg upperThenCount_v4 ab (fnSpec.post args) (fnSpec.post args) (fun out _ => onExit out) args := by
    intro args ab; dsimp only [fnSpec, upperThenCountSpec]; apply L.pure_sepConj_elim_left; intro hArgs; subst hArgs
    have hB := upperThenCount_wp_erased symAddr cfg ab (fun out _ => onExit out) bufBase frameBase extraBase bufBs frameBs extraBs hNoWrap AtomSep.emp
    dsimp only at hB; rw [AtomSep.sepConj_emp] at hB
    exact L.entails_trans hB (wpFn_mono arm64V4Arch .erased envCtx cfg upperThenCount_v4 ab
      (fun _ => by rw [AtomSep.sepConj_emp]; exact L.entails_refl _) (fun _ => L.pure_elim (fun h => h.elim)) (fun _ _ h => h) _)
  exact ⟨abiCallOk_of_wpFn (fun _ _ => calleeSavedPreserved_of_aapcs64Default) hLower hWp,
    fnSpecAt_of_wpFn (callConvToCallSig?_aapcs64Default stackNeed .sysv) (fun _ _ => calleeSavedPreserved_of_aapcs64Default) hLower hWp⟩

end ProofLib.Arm64.Testing.V4.Pilots.MicroPilot
