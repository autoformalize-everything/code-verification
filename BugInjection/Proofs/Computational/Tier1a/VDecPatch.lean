/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnLift
public import ProofLib.VDec.IR.WP

/-!
# Single-Block Patch Transfer for `VDec.Lift.checkFnDecompiled` (`VDecPatch`)

Given a pre-certified clean `checkFnDecompiled atom cfg hints ir = true` from
`GeneratedLean.VDec.*` and a mutant `atom'` differing from `atom` only inside a
single block `k` (e.g., `Natural/Bug03`, `Natural/Bug31`, `Natural/Bug18`),
certifies `checkFnDecompiled atom' cfg' hints ir' = true` by checking ONLY the
patched block `k` in milliseconds instead of re-verifying the entire function.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.VDecPatch

open Arm64 (word32OfBytesLE)
open AtomSep.ObjLink (
  AtomId CodeAtom TargetRef relaxableAdrpAddAt relaxableGotPairAt
)
open VDec.IR (
  AllocaId BasicBlock BlockId CalleeEnv IRFn IRReachesExit SymId Term Val
  wpBlock wpOps_mono wpSwitch wpTerm
)
open VDec.Lift (
  FnHints FnMachBlock FnMachCFG FnMachInst checkFnDecompiled checkFnMachAtom
  checkFnMachBlock checkFnMachBlocks checkFnMachBlocksSym checkFnMachInst
  checkFnMachInstSym checkFnMachInsts checkFnMachInstsSym findFnBlockByOffAux
  fnMachInstsByteLen liftFn liftFnBlock liftFnBlocks liftFnTerm
  resolveFnBranchTarget
)

/-- Byte span covered by a `FnMachBlock` (instructions + optional terminator). -/
def blockByteLen (b : FnMachBlock) : Nat :=
  fnMachInstsByteLen b.insts +
    match b.term with | none => 0 | some t => t.byteSize

/-- True when `mi` is neither `.selfCall` nor `.selfTailCall`. -/
def instNoSelfCall (mi : FnMachInst) : Bool :=
  match mi.reloc with
  | .selfCall _ _ _ _ _ _ _ | .selfTailCall _ _ _ _ => false
  | _ => true

/-- True when no instruction or terminator in `b` is a self-call. -/
def blockNoSelfCall (b : FnMachBlock) : Bool :=
  b.insts.all instNoSelfCall &&
    match b.term with | none => true | some t => instNoSelfCall t

private theorem word32OfBytesLE_congr {bs1 bs2 : List (BitVec 8)} {off : Nat}
    (h : ∀ j, j < 4 → bs1[off + j]? = bs2[off + j]?) :
    word32OfBytesLE bs1 off = word32OfBytesLE bs2 off := by
  have hget : ∀ k, k < 4 → bs1.getD (off + k) 0#8 = bs2.getD (off + k) 0#8 := fun k hk => by
    simp only [List.getD_eq_getElem?_getD, h k hk]
  unfold word32OfBytesLE
  rw [show bs1.getD off 0#8 = bs2.getD off 0#8 by simpa using hget 0 (by omega),
    hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]

private theorem checkFnMachInst_congr {a1 a2 : CodeAtom} {off : Nat}
    {mi : FnMachInst} {allowGot : Bool}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (hbytes : ∀ i, off ≤ i → i < off + mi.byteSize → a1.bytes[i]? = a2.bytes[i]?) :
    checkFnMachInst a1 off mi allowGot = checkFnMachInst a2 off mi allowGot := by
  have hw : ∀ d, d + 4 ≤ mi.byteSize →
      word32OfBytesLE a1.bytes (off + d) = word32OfBytesLE a2.bytes (off + d) :=
    fun d hd => word32OfBytesLE_congr fun j hj => hbytes (off + d + j) (by omega) (by omega)
  have hw0 : 4 ≤ mi.byteSize → word32OfBytesLE a1.bytes off = word32OfBytesLE a2.bytes off :=
    fun h => by simpa using hw 0 h
  unfold checkFnMachInst; dsimp only; rw [hlen]
  split
  · rfl
  · cases hr : mi.reloc with
    | adrpAdd _ _ _ _ =>
      have hsz : mi.byteSize = 8 := by simp [FnMachInst.byteSize, hr]
      rw [show relaxableAdrpAddAt a1 off = relaxableAdrpAddAt a2 off by
        unfold relaxableAdrpAddAt; rw [hrel, hw0 (by omega), hw 4 (by omega)]]
    | gotPair _ _ _ =>
      have hsz : mi.byteSize = 8 := by simp [FnMachInst.byteSize, hr]
      rw [show relaxableGotPairAt a1 off = relaxableGotPairAt a2 off by
        unfold relaxableGotPairAt; rw [hrel, hw0 (by omega), hw 4 (by omega)]]
    | stackProbeLoop _ _ _ =>
      have hsz : mi.byteSize = 16 := by simp [FnMachInst.byteSize, hr]
      rw [hrel, hw0 (by omega), hw 4 (by omega), hw 8 (by omega), hw 12 (by omega)]
    | _ =>
      have hsz : mi.byteSize = 4 := by simp [FnMachInst.byteSize, hr]
      rw [hrel, hw0 (by omega)]

private theorem checkFnMachInsts_congr {a1 a2 : CodeAtom} {allowGot : Bool}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs) :
    ∀ (off : Nat) (insts : List FnMachInst),
      (∀ i, off ≤ i → i < off + fnMachInstsByteLen insts → a1.bytes[i]? = a2.bytes[i]?) →
      checkFnMachInsts a1 off insts allowGot = checkFnMachInsts a2 off insts allowGot
  | _, [], _ => rfl
  | off, mi :: rest, hbytes => by
    unfold checkFnMachInsts
    have hlen_add : fnMachInstsByteLen (mi :: rest) = mi.byteSize + fnMachInstsByteLen rest := rfl
    rw [checkFnMachInst_congr (mi := mi) (allowGot := allowGot) hlen hrel
        (fun i hlo hhi => hbytes i hlo (by rw [hlen_add]; omega)),
      checkFnMachInsts_congr (allowGot := allowGot) hlen hrel (off + mi.byteSize) rest
        (fun i hlo hhi => hbytes i (by omega) (by rw [hlen_add]; omega))]

theorem checkFnMachBlock_congr {a1 a2 : CodeAtom} {b : FnMachBlock} {allowGot : Bool}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (hbytes : ∀ i, b.startOff ≤ i → i < b.startOff + blockByteLen b →
      a1.bytes[i]? = a2.bytes[i]?) :
    checkFnMachBlock a1 b allowGot = checkFnMachBlock a2 b allowGot := by
  unfold checkFnMachBlock
  rw [checkFnMachInsts_congr (allowGot := allowGot) hlen hrel b.startOff b.insts
    (fun i hlo hhi => hbytes i hlo (by unfold blockByteLen; cases b.term <;> omega))]
  cases ht : b.term with
  | none => rfl
  | some t =>
    dsimp only
    rw [checkFnMachInst_congr (mi := t) (allowGot := allowGot) hlen hrel
      (off := b.startOff + fnMachInstsByteLen b.insts)
      (fun i hlo hhi => hbytes i (by omega) (by unfold blockByteLen; rw [ht]; dsimp only; omega))]

private theorem checkFnMachInstSym_indep {symSigs : List (TargetRef × Nat × Nat)}
    {sretSyms : List SymId} {mi : FnMachInst} {id1 id2 : Option AtomId}
    {symSimdSigs : List (SymId × Nat × Nat)} (hns : instNoSelfCall mi = true) :
    checkFnMachInstSym symSigs mi sretSyms id1 symSimdSigs =
      checkFnMachInstSym symSigs mi sretSyms id2 symSimdSigs := by
  unfold instNoSelfCall at hns; cases hr : mi.reloc <;> simp [checkFnMachInstSym, hr] at hns ⊢

private theorem checkFnMachInstsSym_indep {symSigs : List (TargetRef × Nat × Nat)}
    {sretSyms : List SymId} {id1 id2 : Option AtomId}
    {symSimdSigs : List (SymId × Nat × Nat)} :
    ∀ insts : List FnMachInst, insts.all instNoSelfCall = true →
      checkFnMachInstsSym symSigs insts sretSyms id1 symSimdSigs =
        checkFnMachInstsSym symSigs insts sretSyms id2 symSimdSigs
  | [], _ => rfl
  | mi :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold checkFnMachInstsSym
    rw [checkFnMachInstSym_indep hall.1, checkFnMachInstsSym_indep rest hall.2]

private theorem checkFnMachBlockSym_head {symSigs : List (TargetRef × Nat × Nat)}
    {sretSyms : List SymId} {id1 id2 : Option AtomId}
    {symSimdSigs : List (SymId × Nat × Nat)} (b : FnMachBlock)
    (h1 : checkFnMachInstsSym symSigs b.insts sretSyms id1 symSimdSigs = true)
    (h2 : (match b.term with
      | none => true | some t => checkFnMachInstSym symSigs t sretSyms id1 symSimdSigs) = true)
    (ha : blockNoSelfCall b = true) :
    checkFnMachInstsSym symSigs b.insts sretSyms id2 symSimdSigs = true ∧
      (match b.term with
        | none => true | some t => checkFnMachInstSym symSigs t sretSyms id2 symSimdSigs) = true := by
  simp only [blockNoSelfCall, Bool.and_eq_true] at ha
  refine ⟨by rwa [← checkFnMachInstsSym_indep b.insts ha.1], ?_⟩
  cases ht : b.term with
  | none => rfl
  | some t => simp only [ht] at h2 ha ⊢; rwa [← checkFnMachInstSym_indep ha.2]

private theorem checkFnMachBlocksSym_indep {symSigs : List (TargetRef × Nat × Nat)}
    {sretSyms : List SymId} {id1 id2 : Option AtomId}
    {symSimdSigs : List (SymId × Nat × Nat)} :
    ∀ l : List FnMachBlock, checkFnMachBlocksSym symSigs l sretSyms id1 symSimdSigs = true →
      l.all blockNoSelfCall = true →
      checkFnMachBlocksSym symSigs l sretSyms id2 symSimdSigs = true
  | [], _, _ => rfl
  | x :: xs, hc, ha => by
    simp only [checkFnMachBlocksSym, List.all_cons, Bool.and_eq_true] at hc ha ⊢
    exact ⟨checkFnMachBlockSym_head x hc.1.1 hc.1.2 ha.1, checkFnMachBlocksSym_indep xs hc.2 ha.2⟩

private theorem checkFnMachBlocksSym_set {symSigs : List (TargetRef × Nat × Nat)}
    {sretSyms : List SymId} {id1 id2 : Option AtomId}
    {symSimdSigs : List (SymId × Nat × Nat)} :
    ∀ (bs : List FnMachBlock) (k : Nat) (blk' : FnMachBlock),
      checkFnMachBlocksSym symSigs bs sretSyms id1 symSimdSigs = true →
      bs.all blockNoSelfCall = true →
      checkFnMachBlocksSym symSigs [blk'] sretSyms id2 symSimdSigs = true →
      checkFnMachBlocksSym symSigs (bs.set k blk') sretSyms id2 symSimdSigs = true
  | [], _, _, _, _, _ => rfl
  | _ :: rest, 0, blk', hc, ha, hblk' => by
    simp only [List.set, checkFnMachBlocksSym, List.all_cons, Bool.and_eq_true] at hc ha hblk' ⊢
    exact ⟨hblk'.1, checkFnMachBlocksSym_indep rest hc.2 ha.2⟩
  | b :: rest, k + 1, blk', hc, ha, hblk' => by
    simp only [List.set, checkFnMachBlocksSym, List.all_cons, Bool.and_eq_true] at hc ha ⊢
    exact ⟨checkFnMachBlockSym_head b hc.1.1 hc.1.2 ha.1,
      checkFnMachBlocksSym_set rest k blk' hc.2 ha.2 hblk'⟩

private theorem findFnBlockByOffAux_set (targetOff : Nat) :
    ∀ (idx k : Nat) (bs : List FnMachBlock) (blk' : FnMachBlock),
      (∀ b, bs[k]? = some b → blk'.startOff = b.startOff) →
      findFnBlockByOffAux targetOff idx (bs.set k blk') = findFnBlockByOffAux targetOff idx bs
  | _, _, [], _, _ => rfl
  | idx, 0, b :: _, blk', hs => by simp [List.set, findFnBlockByOffAux, hs b rfl]
  | idx, k + 1, _ :: rest, blk', hs => by
    simp only [List.set, findFnBlockByOffAux]; split
    · rfl
    · exact findFnBlockByOffAux_set targetOff (idx + 1) k rest blk' fun x hx => hs x hx

private theorem liftFnBlock_congr_cfg {m1 m2 : FnMachCFG} {hints : FnHints}
    {bid : Nat} {b : FnMachBlock} {flavor : AtomSep.AbiFlavor}
    (hfind : m1.findBlockByOff = m2.findBlockByOff)
    (hsigs : m1.symSigs = m2.symSigs) (hsimd : m1.symSimdSigs = m2.symSimdSigs) :
    liftFnBlock m1 hints bid b flavor = liftFnBlock m2 hints bid b flavor := by
  unfold liftFnBlock liftFnTerm; simp only [resolveFnBranchTarget, hfind, hsigs, hsimd]

private theorem liftFnBlocks_congr_cfg {m1 m2 : FnMachCFG} {hints : FnHints}
    {flavor : AtomSep.AbiFlavor}
    (hfind : m1.findBlockByOff = m2.findBlockByOff)
    (hsigs : m1.symSigs = m2.symSigs) (hsimd : m1.symSimdSigs = m2.symSimdSigs) :
    ∀ (i : Nat) (xs : List FnMachBlock),
      liftFnBlocks m1 hints i xs flavor = liftFnBlocks m2 hints i xs flavor
  | _, [] => rfl
  | i, x :: xs => by
    unfold liftFnBlocks
    rw [liftFnBlock_congr_cfg hfind hsigs hsimd, liftFnBlocks_congr_cfg hfind hsigs hsimd (i + 1) xs]

private theorem liftFnBlocks_set {m1 m2 : FnMachCFG} {hints : FnHints}
    {flavor : AtomSep.AbiFlavor}
    (hfind : m1.findBlockByOff = m2.findBlockByOff)
    (hsigs : m1.symSigs = m2.symSigs) (hsimd : m1.symSimdSigs = m2.symSimdSigs) :
    ∀ (idx k : Nat) (bs : List FnMachBlock) (irs : List BasicBlock)
      (blk' : FnMachBlock) (irBlk' : BasicBlock),
      liftFnBlocks m1 hints idx bs flavor = some irs →
      liftFnBlock m2 hints (idx + k) blk' flavor = some irBlk' →
      liftFnBlocks m2 hints idx (bs.set k blk') flavor = some (irs.set k irBlk')
  | _, _, [], [], _, _, _, _ => rfl
  | _, _, [], _ :: _, _, _, h, _ => by simp [liftFnBlocks] at h
  | idx, _, b :: rest, [], _, _, h, _ => by
    unfold liftFnBlocks at h
    cases hb : liftFnBlock m1 hints idx b flavor <;> simp [hb] at h
    cases hr : liftFnBlocks m1 hints (idx + 1) rest flavor <;> simp [hr] at h
  | idx, 0, b :: rest, _ :: irRest, blk', irBlk', h, hblk' => by
    unfold liftFnBlocks at h
    cases hb : liftFnBlock m1 hints idx b flavor <;> simp [hb] at h
    cases hr : liftFnBlocks m1 hints (idx + 1) rest flavor <;> simp [hr] at h
    rcases h with ⟨_, rfl⟩
    simp only [List.set, liftFnBlocks, show liftFnBlock m2 hints idx blk' flavor = some irBlk' by
      simpa using hblk', ← liftFnBlocks_congr_cfg hfind hsigs hsimd (idx + 1) rest, hr, bind, Option.bind]
  | idx, k + 1, b :: rest, _ :: irRest, blk', irBlk', h, hblk' => by
    unfold liftFnBlocks at h
    cases hb : liftFnBlock m1 hints idx b flavor <;> simp [hb] at h
    cases hr : liftFnBlocks m1 hints (idx + 1) rest flavor <;> simp [hr] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [List.set, liftFnBlocks, ← liftFnBlock_congr_cfg hfind hsigs hsimd, hb,
      liftFnBlocks_set hfind hsigs hsimd (idx + 1) k rest _ blk' irBlk' hr
        (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hblk'), bind, Option.bind]

private theorem checkFnMachBlocks_congr {a1 a2 : CodeAtom} {lo hi : Nat}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (houtside : ∀ i, i < lo ∨ hi ≤ i → a1.bytes[i]? = a2.bytes[i]?) :
    ∀ l : List FnMachBlock, checkFnMachBlocks a1 l = true →
      (∀ (j : Nat) (x : FnMachBlock), l[j]? = some x →
        x.startOff + blockByteLen x ≤ lo ∨ hi ≤ x.startOff) →
      checkFnMachBlocks a2 l = true
  | [], _, _ => rfl
  | x :: xs, hl, hd => by
    simp only [checkFnMachBlocks, Bool.and_eq_true] at hl ⊢
    have hx := hd 0 x rfl
    exact ⟨checkFnMachBlock_congr (a1 := a1) (a2 := a2) (b := x) (allowGot := false) hlen hrel
        (fun i hlo hhi => houtside i (by omega)) ▸ hl.1,
      checkFnMachBlocks_congr hlen hrel houtside xs hl.2 fun j y hy => hd (j + 1) y hy⟩

private theorem checkFnMachBlocks_set {a1 a2 : CodeAtom} {lo hi : Nat}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (houtside : ∀ i, i < lo ∨ hi ≤ i → a1.bytes[i]? = a2.bytes[i]?) :
    ∀ (bs : List FnMachBlock) (k : Nat) (blk' : FnMachBlock),
      checkFnMachBlocks a1 bs = true → checkFnMachBlock a2 blk' = true →
      (∀ (j : Nat) (b : FnMachBlock), j ≠ k → bs[j]? = some b →
        b.startOff + blockByteLen b ≤ lo ∨ hi ≤ b.startOff) →
      checkFnMachBlocks a2 (bs.set k blk') = true
  | [], _, _, _, _, _ => rfl
  | _ :: rest, 0, blk', hc, hblk', hdisj => by
    simp only [List.set, checkFnMachBlocks, Bool.and_eq_true] at hc ⊢
    exact ⟨hblk', checkFnMachBlocks_congr hlen hrel houtside rest hc.2
      fun j y hy => hdisj (j + 1) y (by omega) hy⟩
  | b :: rest, k + 1, blk', hc, hblk', hdisj => by
    simp only [List.set, checkFnMachBlocks, Bool.and_eq_true] at hc ⊢
    have hb := hdisj 0 b (by omega) rfl
    exact ⟨checkFnMachBlock_congr (a1 := a1) (a2 := a2) (b := b) (allowGot := false) hlen hrel
        (fun i hlo hhi => houtside i (by omega)) ▸ hc.1,
      checkFnMachBlocks_set hlen hrel houtside rest k blk' hc.2 hblk'
        fun j y hj hy => hdisj (j + 1) y (by omega) hy⟩

/-- Certify a single-block patched `CodeAtom` (`atom'`) from an already-certified
clean `checkFnDecompiled atom cfg hints ir = true` by checking ONLY block `k`. -/
theorem checkFnDecompiled_patch_block
    {atom atom' : CodeAtom} {cfg : FnMachCFG} {hints : FnHints} {ir : IRFn}
    (k lo hi : Nat) (blk' : FnMachBlock) (irBlk' : BasicBlock)
    (hclean : checkFnDecompiled atom cfg hints ir = true)
    (halign : atom'.align = atom.align) (hlen : atom'.bytes.length = atom.bytes.length)
    (hrel : atom'.relocs = atom.relocs)
    (houtside : ∀ i, i < lo ∨ hi ≤ i → atom.bytes[i]? = atom'.bytes[i]?)
    (hstart : ∀ b, cfg.blocks[k]? = some b → blk'.startOff = b.startOff)
    (hdisj : (cfg.blocks.zipIdx.all fun (b, j) =>
      j == k || decide (b.startOff + blockByteLen b ≤ lo) ||
      decide (hi ≤ b.startOff)) = true)
    (hnoself : cfg.blocks.all blockNoSelfCall = true)
    (hblk_mach : checkFnMachBlock atom' blk' = true)
    (hblk_sym : checkFnMachBlocksSym cfg.symSigs [blk'] cfg.sretSyms
      (some atom'.id) cfg.symSimdSigs = true)
    (hblk_lift : liftFnBlock { cfg with blocks := cfg.blocks.set k blk' }
      hints k blk' = some irBlk') :
    checkFnDecompiled atom'
      { cfg with blocks := cfg.blocks.set k blk' } hints
      { ir with blocks := ir.blocks.set k irBlk' } = true := by
  let cfg' : FnMachCFG := { cfg with blocks := cfg.blocks.set k blk' }
  unfold checkFnDecompiled at hclean ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hclean ⊢
  rcases hclean with ⟨hmach, hlift⟩
  have hdisj' : ∀ j b, j ≠ k → cfg.blocks[j]? = some b →
      b.startOff + blockByteLen b ≤ lo ∨ hi ≤ b.startOff := fun j b hj hb => by
    have hok := List.all_eq_true.mp hdisj (b, j)
      (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hb))
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with (h | h) | h
    · exact absurd h hj
    · exact Or.inl h
    · exact Or.inr h
  constructor
  · unfold checkFnMachAtom at hmach ⊢; simp only [Bool.and_eq_true] at hmach ⊢
    exact ⟨⟨by rw [halign]; exact hmach.1.1,
      checkFnMachBlocks_set hlen.symm hrel.symm houtside cfg.blocks k blk' hmach.1.2 hblk_mach hdisj'⟩,
      checkFnMachBlocksSym_set cfg.blocks k blk' hmach.2 hnoself hblk_sym⟩
  · have hfind : cfg.findBlockByOff = cfg'.findBlockByOff := funext fun targetOff =>
      (findFnBlockByOffAux_set targetOff 0 k cfg.blocks blk' hstart).symm
    unfold liftFn at hlift ⊢
    cases hv : hints.layout.checkValid; · simp [hv] at hlift
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift ⊢
    cases hbl : (hints.blockIns.length != cfg.blocks.length); rotate_left 1; · simp [hbl] at hlift
    simp only [List.length_set, hbl, Bool.false_eq_true, ↓reduceIte] at hlift ⊢
    cases hbin : hints.blockIns[cfg.entry]?; · simp [hbin] at hlift
    rename_i entryBin; simp only [hbin, bind, Option.bind] at hlift ⊢
    cases hmb : cfg.blocks[cfg.entry]?; · simp [hmb] at hlift
    rename_i entryMb; simp only [hmb] at hlift
    have ⟨mb', hmb', hst'⟩ : ∃ mb', (cfg.blocks.set k blk')[cfg.entry]? = some mb' ∧
        mb'.startOff = entryMb.startOff := by
      by_cases he : cfg.entry = k
      · subst he; exact ⟨blk', by simp [(List.getElem?_eq_some_iff.mp hmb).1], hstart entryMb hmb⟩
      · exact ⟨entryMb, by rw [List.getElem?_set_ne (Ne.symm he), hmb], rfl⟩
    simp only [hmb', hst']
    cases hso : (entryMb.startOff != 0); rotate_left 1; · simp [hso] at hlift
    simp only [hso, Bool.false_eq_true, ↓reduceIte] at hlift ⊢
    cases hce : VDec.Lift.checkEntryBin entryBin hints.layout.numStackArgs; · simp [hce] at hlift
    simp only [hce, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift ⊢
    cases hlb : liftFnBlocks cfg hints 0 cfg.blocks .sysv; · simp [hlb] at hlift
    rename_i irBlocks; simp only [hlb, Option.some.injEq] at hlift
    have hlb' := liftFnBlocks_set hfind rfl rfl 0 k cfg.blocks irBlocks blk' irBlk' hlb
      (by simpa using hblk_lift)
    dsimp only [cfg'] at hlb'; rw [← hlift, hlb']

/-! ## IR Block-Graph Transfer (`irReachesExit_map_fn`, `irReachesExit_bind_map`) -/

/-- List of direct successor block IDs referenced by an IR terminator. -/
def termSuccs : Term → List BlockId
  | .jump b _ => [b]
  | .condBr _ tb _ fb _ => [tb, fb]
  | .switch _ cases => cases.map (fun c => c.2.1)
  | _ => []

private theorem wpSwitch_restrict_succs
    {j : BlockId → List Val → AtomSep.SepProp → Prop}
    {env : List Val} {v : BitVec 64} {P : AtomSep.SepProp}
    {cases : List (BitVec 64 × BlockId × List Nat)}
    (h : wpSwitch j env v P cases) :
    wpSwitch (fun b a Q => b ∈ cases.map (fun c => c.2.1) ∧ j b a Q) env v P cases := by
  induction cases with
  | nil => exact h
  | cons c rest ih =>
    rcases c with ⟨k, tgt, args⟩
    exact ⟨fun heq => ⟨by simp, h.1 heq⟩, fun hne =>
      VDec.IR.wpSwitch_mono (fun _ _ _ ⟨hm, hj⟩ => ⟨by simp [hm], hj⟩) (ih (h.2 hne))⟩

private theorem wpTerm_restrict_succs {callees : CalleeEnv}
    {j : BlockId → List Val → AtomSep.SepProp → Prop}
    {r tr : List Val → AtomSep.SepProp → Prop}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {t : Term} {env : List Val} {P : AtomSep.SepProp}
    (h : wpTerm callees j r t env P allocas allocaBase tr) :
    wpTerm callees (fun b a Q => b ∈ termSuccs t ∧ j b a Q) r t env P
      allocas allocaBase tr := by
  cases t with
  | jump _ _ => exact ⟨by simp [termSuccs], h⟩
  | condBr _ _ _ _ _ => exact ⟨fun ht => ⟨by simp [termSuccs], h.1 ht⟩,
      fun hf => ⟨by simp [termSuccs], h.2 hf⟩⟩
  | switch _ _ => exact wpSwitch_restrict_succs h
  | _ => exact h

/-- Dead block (`ops := [], term := .unreachable`) whose `wpBlock` is `False`,
used to enforce early-exit handoff at a patched block `k`. -/
def deadBlock : BasicBlock := { params := [], ops := [], term := .unreachable }

private theorem irReachesExit_of_wpOps_nil_false {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → AtomSep.SepProp}
    {exitHook : BlockId → List Val → AtomSep.SepProp → Prop} {bid : BlockId}
    {args : List Val} {ops : List VDec.IR.Op} {env : List Val} {P : AtomSep.SepProp}
    {k : List Val → AtomSep.SepProp → Prop}
    (h : VDec.IR.wpOps callees allocaBase ops env P k)
    (hops : ops = []) (hk : ∀ e Q, ¬ k e Q) :
    IRReachesExit fn callees allocaBase post tailPost exitHook bid args P := by
  induction h with
  | nil hk' => exact False.elim (hk _ _ hk')
  | step _ _ => cases hops
  | conseq hpre _ ih => exact .conseq hpre (ih hops hk)
  | bupd _ ih => exact .bupd AtomSep.Entails.rfl (ih hops hk)
  | pure_left _ ih => exact .pure_left fun hp => ih hp hops hk
  | exists_left _ ih => exact .exists_left fun x => ih x hops hk
  | materialize_uninit addr len _ ih =>
    exact .materialize_uninit addr len fun bs hlen => ih bs hlen hops hk

/-- Transfers an `IRReachesExit` derivation from `fn1` to `fn2`, simultaneously
replacing an extra early-exit hook `hook1` with an `IRReachesExit fn2`
continuation `hHook`, assuming `fn1` and `fn2` agree on all non-dead blocks in
the successor-closed region `P_blk` (except possibly at `deadBlock`s, which can
never take `step_block`). -/
theorem irReachesExit_bind_map {fn1 fn2 : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → AtomSep.SepProp}
    {exitHook1 exitHook2 : BlockId → List Val → AtomSep.SepProp → Prop}
    (P_blk : BlockId → Prop) (hAllocas : fn1.allocas = fn2.allocas)
    (hMatch : ∀ b blk, P_blk b → fn1.blocks[b]? = some blk → blk ≠ deadBlock →
      fn2.blocks[b]? = some blk)
    (hClosed : ∀ b blk, P_blk b → fn1.blocks[b]? = some blk → blk ≠ deadBlock →
      ∀ b', b' ∈ termSuccs blk.term → P_blk b')
    (hHook : ∀ bid args P, exitHook1 bid args P →
      IRReachesExit fn2 callees allocaBase post tailPost exitHook2 bid args P)
    {bid : BlockId} {args : List Val} {P : AtomSep.SepProp}
    (hStart : P_blk bid)
    (h : IRReachesExit fn1 callees allocaBase post tailPost exitHook1 bid args P) :
    IRReachesExit fn2 callees allocaBase post tailPost exitHook2 bid args P := by
  induction h with
  | exit_hook hx => exact hHook _ _ _ hx
  | conseq hpre _ ih => exact .conseq hpre (ih hStart)
  | bupd hupd _ ih => exact .bupd hupd (ih hStart)
  | pure_left _ ih => exact .pure_left fun hp => ih hp hStart
  | exists_left _ ih => exact .exists_left fun x => ih x hStart
  | materialize_uninit addr len _ ih =>
    exact .materialize_uninit addr len fun bs hlen => ih bs hlen hStart
  | @step_block bid' args' P' b K hblk hwp _ ih =>
    by_cases hnd : b = deadBlock
    · subst hnd; exact irReachesExit_of_wpOps_nil_false hwp rfl (fun _ _ h => h)
    · have hwp' : wpBlock callees allocaBase b
          (fun nb na Q => nb ∈ termSuccs b.term ∧ K nb na Q)
          (fun rv Q => Q ⊢ |==> post rv) args' P' fn2.allocas
          (fun rv Q => Q ⊢ |==> tailPost rv) := by
        rw [← hAllocas]; exact wpOps_mono (fun _ _ ht => wpTerm_restrict_succs ht) hwp
      exact .step_block (hMatch bid' b hStart hblk hnd) hwp' fun nb na Q ⟨hsucc, hk⟩ =>
        ih nb na Q hk (hClosed bid' b hStart hblk hnd nb hsucc)

/-- Transfers an `IRReachesExit` derivation from `fn1` to `fn2` across any
successor-closed block region `P_blk` on which `fn1` and `fn2` have identical
blocks and identical `allocas`. -/
theorem irReachesExit_map_fn {fn1 fn2 : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → AtomSep.SepProp}
    {exitHook : BlockId → List Val → AtomSep.SepProp → Prop}
    (P_blk : BlockId → Prop) (hAllocas : fn1.allocas = fn2.allocas)
    (hMatch : ∀ b, P_blk b → fn1.blocks[b]? = fn2.blocks[b]?)
    (hClosed : ∀ b blk, P_blk b → fn1.blocks[b]? = some blk →
      ∀ b', b' ∈ termSuccs blk.term → P_blk b')
    {bid : BlockId} {args : List Val} {P : AtomSep.SepProp}
    (hStart : P_blk bid)
    (h : IRReachesExit fn1 callees allocaBase post tailPost exitHook bid args P) :
    IRReachesExit fn2 callees allocaBase post tailPost exitHook bid args P :=
  irReachesExit_bind_map P_blk hAllocas
    (fun b _ hp h1 _ => by rw [← hMatch b hp, h1])
    (fun b blk hp h1 _ => hClosed b blk hp h1)
    (fun _ _ _ => .exit_hook) hStart h

end BugInjection.Proofs.Computational.Tier1a.VDecPatch
