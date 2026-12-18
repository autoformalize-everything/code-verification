/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtra
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttInit
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `FromSeed` Track A (`+0x0044 .. +0x349c`): `SHA3-512` & `3 × 3` `SampleNTT` (`FromSeedSampleNttLoop`)

Proves `step_kp_shift_vecs` (`+0x3068 .. +0x337c`), `step_kp_col_memcpy` (`+0x337c .. +0x3498 ->
+0x02bc .. +0x02d0 ∨ +0x349c`), `step_kp_col_full` (`+0x02d0 .. +0x02d0 ∨ +0x349c`), and the
frozen Track A contract `step_trackA : TrackAContract` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttLoop

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac MachineRegs SepProp StackBelow Reaches regsOwn ptsTo ptsToUninit ptsTo_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.SHA3 (sha3_512List)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx ctx_genKp
  vecSlotsFrom polySlots128 polySlots128_eq_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch (
  kpPullFastTac kpPermFastTac kpMemcpyMatchTac getExprAt sameAddr64Fast collectSepAtomsKp
  mkSepChainKp reassocToRightKp reassocFromRightKp pullIdxFrontKp mayBePersistentAtomKp
  kp_sep_dup_single kp_sep_dup_head kp_cast_entails
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep (kpSubStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  cstC10Val cstC10_ptsTo_split8 sp_off_bnd uninit_split_at ptsTo_merge_at ptsTo_uninit_len
  leBytes128_pair_32 kpConstLowSlots kpConstHighSlots
  kpConstLowSlots_to_uninit kpConstHighSlots_to_uninit kpOuterRegs
  zeroPoly16 sampleMatrixPoly3_of_clamped256
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtra (step_kp_col_to_3068)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttExtract (
  add_eq_hadd reaches_of_entails shift_end
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttInit (step_kp_init)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len bind_regs poly32Bytes poly32Bytes_length
  poly32Bytes_eq_vecs128Bytes poly32Bytes_polyVec128_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  kpHeaderSep aMat9Sep MatRepresents TrackAContract
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zeroPoly bytesToPoly16 sampleNtt sampleMatrixWith Mlkem768FromSeedTerminates
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (Shake128MatrixTerminates)

/-! ## 1. Slot-Expansion & Separation-Logic Demotion Bridges -/

@[expose] def spSlots16 (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) (off k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      spSlots16 sp vecs (off + 16) (k + 1) n

private theorem vecSlotsFrom_sp_eq_spSlots16 (sp : BitVec 64) (vecs : Fin 32 → BitVec 128)
    (baseOff off k n : Nat) :
    vecSlotsFrom (sp + BitVec.ofNat 64 baseOff) .full vecs off k n =
      spSlots16 sp vecs (baseOff + off) k n := by
  induction n generalizing off k with
  | zero => rfl
  | succ m ih =>
    dsimp only [vecSlotsFrom, spSlots16]
    rw [ih (off + 16) (k + 1), show (sp + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 off =
          sp + BitVec.ofNat 64 (baseOff + off) by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        show baseOff + (off + 16) = baseOff + off + 16 by omega]

private theorem spSlots16_eq_ptsTo_poly32Bytes (sp : BitVec 64) (baseOff : Nat)
    (vecs : Fin 32 → BitVec 128) :
    spSlots16 sp vecs baseOff 0 32 =
      ptsTo (sp + BitVec.ofNat 64 baseOff) .full (poly32Bytes vecs) := by
  rw [← Nat.add_zero baseOff, ← vecSlotsFrom_sp_eq_spSlots16, Nat.add_zero,
      ← polySlots128, polySlots128_eq_ptsTo, ← poly32Bytes_eq_vecs128Bytes]

private theorem ptsTo_packHalfwordsLE_eq_slots34 (sp : BitVec 64) (baseOff : Nat)
    {hws : List (BitVec 16)} (hhws : hws.length = 272) :
    let p16 := bytesToPoly16 ((packHalfwordsLE hws).take 512)
    let tail := (packHalfwordsLE hws).drop 512
    ptsTo (sp + BitVec.ofNat 64 baseOff) .full (packHalfwordsLE hws) =
      (spSlots16 sp (PolyVec128 p16) baseOff 0 32 ∗
       ptsTo (sp + BitVec.ofNat 64 (baseOff + 512)) .full (leBytes128 (word128OfBytesLE tail 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (baseOff + 528)) .full (leBytes128 (word128OfBytesLE tail 16))) := by
  intro p16 tail
  have h544 : (packHalfwordsLE hws).length = 544 := by rw [packHalfwordsLE_length, hhws]
  have h512 : ((packHalfwordsLE hws).take 512).length = 512 := by simp [h544]
  have h32 : tail.length = 32 := by dsimp only [tail]; simp [h544]
  have hp32 : (packHalfwordsLE hws).take 512 = poly32Bytes (PolyVec128 p16) :=
    (poly32Bytes_polyVec128_bytesToPoly16 h512).symm
  conv_lhs =>
    rw [← List.take_append_drop 512 (packHalfwordsLE hws),
        ptsTo_append (by simp [h544]), h512,
        show (sp + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 512 =
          sp + BitVec.ofNat 64 (baseOff + 512) by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        hp32, ← spSlots16_eq_ptsTo_poly32Bytes]
  change (spSlots16 sp (PolyVec128 p16) baseOff 0 32 ∗
      ptsTo (sp + BitVec.ofNat 64 (baseOff + 512)) .full tail) = _
  conv_lhs =>
    rw [← leBytes128_pair_32 h32, ptsTo_append (by simp), AtomSep.length_leBytes128,
        show (sp + BitVec.ofNat 64 (baseOff + 512)) + BitVec.ofNat 64 16 =
          sp + BitVec.ofNat 64 (baseOff + 528) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]

private theorem reaches_demote_ptsTo {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ P) post) :
    Reaches onExit pc (ptsTo addr .full bs ∗ P) post :=
  Reaches.bupd_left
    ((AtomSep.sepConj_mono_left P (ptsTo_uninit_len hlen)).trans (AtomSep.bupd_frame_r _ _)) h

private theorem reaches_bupd_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B P : SepProp} {post : BitVec 64 → SepProp}
    (hAB : A ⊢ |==> B) (h : Reaches onExit pc (B ∗ P) post) :
    Reaches onExit pc (A ∗ P) post :=
  Reaches.bupd_left ((AtomSep.sepConj_mono_left P hAB).trans (AtomSep.bupd_frame_r _ _)) h

section KpLoopMeta
open Lean Meta Elab Tactic

meta def matchAtomLoop (s t : Expr) : MetaM Bool := do
  let sc := s.cleanupAnnotations
  let tc := t.cleanupAnnotations
  if sc == tc then return true
  if sc.getAppFn != tc.getAppFn || sc.getAppNumArgs != tc.getAppNumArgs then return false
  if sc.isAppOfArity ``AtomSep.ptsTo 3 || sc.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if !(sc.getArg! 0).hasExprMVar && !(tc.getArg! 0).hasExprMVar then
      unless (← sameAddr64Fast (sc.getArg! 0) (tc.getArg! 0)) do return false
  isDefEq s t

meta partial def permRightChainsLoop (src : Array Expr) (srcChain : Expr)
    (tgt : Array Expr) (tgtChain : Expr) : MetaM Expr := do
  if tgt.isEmpty then return mkApp (mkConst ``AtomSep.Entails.refl) srcChain
  let t0 := getExprAt tgt 0
  let t0c := t0.cleanupAnnotations
  let mut foundIdx? : Option Nat := none
  for i in [0 : src.size] do
    if (getExprAt src i).cleanupAnnotations == t0c then foundIdx? := some i; break
  if foundIdx?.isNone then
    for i in [0 : src.size] do
      if (← matchAtomLoop (getExprAt src i) t0) then foundIdx? := some i; break
  let some idx := foundIdx? | throwError m!"proveSepPermLoop: unmatched RHS atom:\n  {t0}"
  let (pulledArr0, pulledChain0, hPull0) := pullIdxFrontKp src srcChain idx
  let p0 := getExprAt pulledArr0 0
  let srcRest0 := pulledArr0.extract 1 pulledArr0.size
  let tgtRest := tgt.extract 1 tgt.size
  let mayPers := mayBePersistentAtomKp p0
  let hasInSrc ← if !mayPers then Pure.pure false else srcRest0.anyM fun s => matchAtomLoop s t0
  let needDup ← if !mayPers || hasInSrc then Pure.pure false else tgtRest.anyM fun t => matchAtomLoop p0 t
  let (pulledChain, srcRest, srcRestChain, hPull) ← if needDup then
      let inst ← synthInstance (mkApp (mkConst ``AtomSep.SepPersistent) p0)
      if srcRest0.isEmpty then
        let outChain := mkApp2 (mkConst ``AtomSep.sepConj) p0 p0
        let hDup := mkApp2 (mkConst ``kp_sep_dup_single) p0 inst
        Pure.pure (outChain, #[p0], p0, mkAppN (mkConst ``AtomSep.Entails.trans)
          #[srcChain, p0, outChain, hPull0, hDup])
      else
        let rChain := pulledChain0.getArg! 1
        let outChain := mkApp2 (mkConst ``AtomSep.sepConj) p0 pulledChain0
        let hDup := mkApp3 (mkConst ``kp_sep_dup_head) p0 rChain inst
        Pure.pure (outChain, #[p0] ++ srcRest0, pulledChain0, mkAppN (mkConst ``AtomSep.Entails.trans)
          #[srcChain, pulledChain0, outChain, hPull0, hDup])
    else
      let rChain := if srcRest0.isEmpty then mkConst ``AtomSep.emp else pulledChain0.getArg! 1
      Pure.pure (pulledChain0, srcRest0, rChain, hPull0)
  if tgtRest.isEmpty then
    let hToP0 := if srcRest.isEmpty then hPull else
      let hDrop := mkApp2 (mkConst ``AtomSep.sepConj_elim_left) p0 srcRestChain
      mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, pulledChain, p0, hPull, hDrop]
    return if p0 == t0 then hToP0 else mkApp3 (mkConst ``kp_cast_entails) srcChain t0 hToP0
  if srcRest.isEmpty then
    throwError m!"proveSepPermLoop: unmatched RHS atom:\n  {getExprAt tgtRest 0}"
  let tgtRestChain := tgtChain.getArg! 1
  let hRest ← permRightChainsLoop srcRest srcRestChain tgtRest tgtRestChain
  if p0 == t0 then
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[p0, srcRestChain, tgtRestChain, hRest]
    return mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, pulledChain, tgtChain, hPull, hMono]
  else
    let hHead := mkApp3 (mkConst ``kp_cast_entails) p0 t0 (mkApp (mkConst ``AtomSep.Entails.refl) p0)
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[p0, t0, srcRestChain, tgtRestChain, hHead, hRest]
    return mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, pulledChain, tgtChain, hPull, hMono]

meta def proveSepPermLoop (lhs rhs : Expr) : MetaM Expr :=
  AtomSep.SepTacImpl.withSepRecDepth do
    let (srcAtoms, srcChain, hTo) := reassocToRightKp lhs
    let (tgtAtoms, tgtChain, hFrom) := reassocFromRightKp rhs
    let hPerm ← permRightChainsLoop srcAtoms srcChain tgtAtoms tgtChain
    return mkAppN (mkConst ``AtomSep.Entails.trans) #[lhs, srcChain, rhs, hTo,
      mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, tgtChain, rhs, hPerm, hFrom]]

elab "kp_perm_loop" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Entails 2 do
      throwError m!"kp_perm_loop: expected Entails, got:\n  {tgt}"
    g.assign (← proveSepPermLoop (tgt.getArg! 0) (tgt.getArg! 1))
    replaceMainGoal []

elab "kp_perm_infer" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Entails 2 do
      throwError m!"kp_perm_infer: expected Entails, got:\n  {tgt}"
    let lhs := tgt.getArg! 0; let rhs0 := tgt.getArg! 1
    let srcAtoms := collectSepAtomsKp 4096 lhs
    let tgtAtoms0 := collectSepAtomsKp 4096 rhs0
    if h : 0 < tgtAtoms0.size then
      let lastT := (tgtAtoms0[tgtAtoms0.size - 1]).cleanupAnnotations
      if lastT.getAppFn.isMVar then
        let mut used : Array Bool := Array.replicate srcAtoms.size false
        for k in [0 : tgtAtoms0.size - 1] do
          let tk := tgtAtoms0[k]!; let tkc := tk.cleanupAnnotations
          let mut hit? : Option Nat := none
          for i in [0 : srcAtoms.size] do
            if !(used[i]?.getD true) && srcAtoms[i]!.cleanupAnnotations == tkc then
              hit? := some i; break
          if hit?.isNone then
            for i in [0 : srcAtoms.size] do
              if !(used[i]?.getD true) && (← matchAtomLoop srcAtoms[i]! tk) then
                hit? := some i; break
          if let some idx := hit? then used := used.set! idx true
        let mut rem : Array Expr := #[]
        for i in [0 : srcAtoms.size] do
          if !(used[i]?.getD true) then rem := rem.push srcAtoms[i]!
        let _ ← withAssignableSyntheticOpaque (isDefEq lastT (mkSepChainKp rem))
    let rhs ← instantiateMVars rhs0
    g.assign (← proveSepPermLoop lhs rhs)
    replaceMainGoal []
end KpLoopMeta

/-! ## 2. Vector-Shift Permutation (`step_kp_shift_vecs`, `+0x3068 .. +0x337c`) -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def loopWinBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x3068 0x0434

private theorem loopWinBytes_eq :
    loopWinBytes = (generateKeypairAtom.bytes.drop 0x3068).take 0x0434 :=
  fast_slice_eq rfl rfl

private theorem loopWinBytes_len : loopWinBytes.length = 0x0434 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem loopWin_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x3068 ≤ start := by decide)
    (hbnd : start - 0x3068 + len ≤ 0x0434 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x3068) loopWinBytes)).isSome = true := by rfl) :
    sub = (generateKeypairAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := loopWinBytes) (start := start - 0x3068) (len := len) hlen hm
  rw [loopWinBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x3068 + (start - 0x3068) = start by omega] at hsub
  exact hsub

private theorem loopWin_call26_word {off : Nat}
    (hge : 0x3068 ≤ off := by decide)
    (hbnd : off - 0x3068 + 4 ≤ 0x0434 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x3068) loopWinBytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := loopWin_slice_eq (sub := (loopWinBytes.drop (off - 0x3068)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, loopWinBytes_len]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((loopWinBytes.drop (off - 0x3068)).take 4) ((loopWinBytes.drop (off - 0x3068)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      Arm64.word32OfBytesLE xs k = Arm64.word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw generateKeypairAtom.bytes off, ← htake, ← hw loopWinBytes (off - 0x3068),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private def sh0Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x3068 0x100
private def sh1Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x3168 0x0f8
private def sh2Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x3260 0x11c
private def br33dcBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x33dc 0x04
private def st3438Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x3438 0x04
private def ldp337cBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x337c 0x04
private def b3498Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x3498 0x04
private def mem33e0Bytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x33e0 0x20
private def mem343cBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x343c 0x24

private theorem cal_sh0 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 384 sh0Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3068#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 384) (start := 0x3068) (len := 0x100) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_sh1 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 385 sh1Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3168#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 385) (start := 0x3168) (len := 0x0f8) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_sh2 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 386 sh2Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3260#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 386) (start := 0x3260) (len := 0x11c) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_br33dc (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 388 br33dcBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x33dc#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 388) (start := 0x33dc) (len := 0x04) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_st3438 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 389 st3438Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3438#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 389) (start := 0x3438) (len := 0x04) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_ldp337c (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 390 ldp337cBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x337c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 390) (start := 0x337c) (len := 0x04) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_b3498 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 391 b3498Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3498#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 391) (start := 0x3498) (len := 0x04) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_mem33e0 (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 392 mem33e0Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x33e0#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 392) (start := 0x33e0) (len := 0x20) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))
private theorem cal_mem343c (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 393 mem343cBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x343c#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 393) (start := 0x343c) (len := 0x24) loopWin_slice_eq (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))

local macro "kp_memcpy_win" off:num len:num dst:term:max src:term:max
    hpl:term:max hven:term:max hsp:term:max hlen:term:max hdst:term:max hsrc:term:max : tactic =>
  `(tactic| (
    kp_pull_fast (FromSeedLoadedCtx _ ∗ regsOwn _ ∗ StackBelow _ _ ∗ (ptsToUninit $dst $len ∗ ptsTo $src _ _))
    rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
    refine FromSeedSampleNttRules.step_kp_memcpy $hpl (off := $off) (len := $len) rfl $hven
      rfl rfl rfl loopWin_call26_word $hsp rfl rfl rfl $hlen $hdst $hsrc AtomSep.Entails.rfl (fun rbPost => ?_)
    rcases rbPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
    dsimp only [FromSeedSampleNttRules.csRegs]))

set_option maxHeartbeats 800000 in
attribute [local irreducible] PolyVec128 bytesToPoly16 in
theorem step_kp_shift_vecs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {c : Nat} {hws0 hws1 hws2 : List (BitVec 16)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0) (hrb_sp : rb.sp = sp) (hrb_x1 : rb.x1 = BitVec.ofNat 64 (c + 1)) (hrb_x22 : rb.x22 = BitVec.ofNat 64 c)
    (hrb_x26 : rb.x26 = sp + 0x2110#64) (hrb_x27 : rb.x27 = sp + 0x6cf0#64) (hrb_x28 : rb.x28 = pl.atomAddr keccakRcAtom.id)
    (hrb_x29 : rb.x29 = sp + 0x7550#64) (hrb_x21 : rb.x21 = sp + 0x7190#64) (hrb_x23 : rb.x23 = 544#64) (hrb_x24 : rb.x24 = sp + 0x4410#64)
    (hhws0 : hws0.length = 272) (hhws1 : hws1.length = 272) (hhws2 : hws2.length = 272)
    (hcont : ∀ rbS : MachineRegs,
      let p0 := bytesToPoly16 ((packHalfwordsLE hws0).take 512)
      let p1 := bytesToPoly16 ((packHalfwordsLE hws1).take 512)
      let p2 := bytesToPoly16 ((packHalfwordsLE hws2).take 512)
      rbS.sp = sp → rbS.x1 = BitVec.ofNat 64 (c + 1) → rbS.x19 = 0#64 → rbS.x21 = sp + 0x7190#64 →
      rbS.x22 = BitVec.ofNat 64 c → rbS.x23 = 544#64 → rbS.x24 = sp + 0x4410#64 → rbS.x26 = sp + 0x2110#64 →
      rbS.x27 = sp + 0x6cf0#64 → rbS.x28 = pl.atomAddr keccakRcAtom.id → rbS.x29 = sp + 0x7550#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x337c#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbS ∗ kpConstLowSlots sp ∗ ptsToUninit (sp + 0x4410#64) 16 ∗
          ptsTo (sp + 0x4420#64) .full (poly32Bytes (PolyVec128 p0)) ∗
          ptsTo (sp + 0x4620#64) .full (poly32Bytes (PolyVec128 p1)) ∗
          ptsTo (sp + 0x4820#64) .full (poly32Bytes (PolyVec128 p2)) ∗
          ptsToUninit (sp + 0x4a20#64) 80 ∗ Q) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x3068#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ kpConstLowSlots sp ∗
        ptsTo (sp + 0x4410#64) .full (packHalfwordsLE hws0) ∗
        ptsTo (sp + 0x4630#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x4850#64) .full (packHalfwordsLE hws2) ∗ Q) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hrb_sp hrb_x1 hrb_x21 hrb_x22 hrb_x23 hrb_x24 hrb_x26 hrb_x27 hrb_x28 hrb_x29
  subst spR x1 x21 x22 x23 x24 x26 x27 x28 x29
  have hs0 := ptsTo_packHalfwordsLE_eq_slots34 sp 0x4410 hhws0
  have hs1 := ptsTo_packHalfwordsLE_eq_slots34 sp 0x4630 hhws1
  have hs2 := ptsTo_packHalfwordsLE_eq_slots34 sp 0x4850 hhws2
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hs0 hs1 hs2
  rw [hs0, hs1, hs2]; unfold kpConstLowSlots
  dsimp only [spSlots16, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  simp only [AtomSep.sepConj_emp]
  kp_with_sub (cal_sh0 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x3068#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3068#64)).atomAddr (subAtom 384 sh0Bytes).id from rfl]
  kp_focus_offs_ext sp [0x4420, 0x4430, 0x4440, 0x4450, 0x4460, 0x4470, 0x4480, 0x4490, 0x44a0, 0x44b0, 0x44c0, 0x44d0, 0x44e0, 0x44f0, 0x4500, 0x4510, 0x4520, 0x4530, 0x4540, 0x4550, 0x4560, 0x4570, 0x4580, 0x4590, 0x45a0, 0x45b0, 0x45c0, 0x45d0, 0x45e0, 0x45f0, 0x4600, 0x4630, 0x4640, 0x4800]
  intro R_sh0 hR_sh0; ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_sh0
  rw [shift_end pl 384 0x3068 0x100 0x3168 sh0Bytes rfl]; kp_with_sub (cal_sh1 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x3168#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3168#64)).atomAddr (subAtom 385 sh1Bytes).id from rfl]
  kp_focus_offs_ext sp [0x50, 0x4410, 0x4610, 0x4620, 0x4630, 0x4640, 0x4650, 0x4660, 0x4670, 0x4680, 0x4690, 0x46a0, 0x46b0, 0x46c0, 0x46d0, 0x46e0, 0x46f0, 0x4700, 0x4710, 0x4720, 0x4730, 0x4740, 0x4750, 0x4760, 0x4770, 0x4780, 0x4790, 0x47a0, 0x47b0, 0x47c0, 0x47d0, 0x47e0, 0x47f0, 0x4810, 0x4820]
  intro R_sh1 hR_sh1; ntt768_chunk_steps (latch := false) to 0xf8
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_sh1
  rw [shift_end pl 385 0x3168 0xf8 0x3260 sh1Bytes rfl]
  kp_pull_fast (ptsTo (sp + 0x4410#64) .full _)
  rw [cstC10_ptsTo_split8 (sp + 0x4410#64),
      show (sp + 0x4410#64) + 8#64 = sp + 0x4418#64 by rw [BitVec.add_assoc]; rfl]
  kp_with_sub (cal_sh2 pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x3260#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3260#64)).atomAddr (subAtom 386 sh2Bytes).id from rfl]
  kp_focus_offs_ext sp [0x4410, 0x4420, 0x47f0, 0x4800, 0x4810, 0x4820, 0x4830, 0x4840, 0x4850, 0x4860, 0x4870, 0x4880, 0x4890, 0x48a0, 0x48b0, 0x48c0, 0x48d0, 0x48e0, 0x48f0, 0x4900, 0x4910, 0x4920, 0x4930, 0x4940, 0x4950, 0x4960, 0x4970, 0x4980, 0x4990, 0x49a0, 0x49b0, 0x49c0, 0x49d0, 0x49e0, 0x49f0, 0x4a00, 0x4a10, 0x4a20, 0x4a30, 0x4a40]
  intro R_sh2 hR_sh2; ntt768_chunk_steps (latch := false) to 0x118
  sym_branch hbr
  · exfalso; change (0#64 == 3#64) = true at hbr; exact absurd hbr (by decide)
  · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_sh2
    rw [shift_end pl 386 0x3260 0x11c 0x337c sh2Bytes rfl]
    kp_free_range sp 0x4410 0x4420; kp_free_range sp 0x4a20 0x4a70
    grab_regs_own rbS
    have hcS := hcont rbS (by subst rbS; rfl) (by subst rbS; rfl) (by subst rbS; rfl)
      (by subst rbS; rfl) (by subst rbS; rfl) (by subst rbS; rfl) (by subst rbS; rfl)
      (by subst rbS; rfl) (by subst rbS; rfl) (by subst rbS; rfl) (by subst rbS; rfl)
    rw [← spSlots16_eq_ptsTo_poly32Bytes sp 0x4420,
        ← spSlots16_eq_ptsTo_poly32Bytes sp 0x4620,
        ← spSlots16_eq_ptsTo_poly32Bytes sp 0x4820] at hcS
    unfold kpConstLowSlots at hcS
    dsimp only [spSlots16, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat] at hcS
    simp only [AtomSep.sepConj_emp] at hcS
    exact Reaches.mono_pre (by subst rbS; kp_perm_fast) hcS

/-! ## 3. 9-`memcpy` Column Write-Back & Outer Loop Edge (`+0x337c .. +0x3498 -> +0x02bc`) -/

private theorem hadd_2730 (sp : BitVec 64) : (sp + 8192#64) + 1840#64 = sp + 0x2730#64 := by rw [BitVec.add_assoc]; rfl
private theorem hadd_2738 (sp : BitVec 64) : (sp + 0x2730#64) + 8#64 = sp + 0x2738#64 := by rw [BitVec.add_assoc]; rfl
private theorem hadd_6cf0 (sp : BitVec 64) : (sp + 24576#64) + 3312#64 = sp + 0x6cf0#64 := by rw [BitVec.add_assoc]; rfl
private theorem hadd_6cf8 (sp : BitVec 64) : (sp + 0x6cf0#64) + 8#64 = sp + 0x6cf8#64 := by rw [BitVec.add_assoc]; rfl
private theorem hadd_4410 (sp : BitVec 64) : (sp + 16384#64) + 1040#64 = sp + 0x4410#64 := by rw [BitVec.add_assoc]; rfl
private theorem hadd_4820 (sp : BitVec 64) : (sp + 0x4410#64) + 1040#64 = sp + 0x4820#64 := by rw [BitVec.add_assoc]; rfl

set_option maxHeartbeats 800000 in
theorem step_kp_col_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (rbS : MachineRegs) {sp dst0 dst1 dst2 : BitVec 64}
    {remCap c dstOff : Nat} {bs0 bs1 bs2 : List (BitVec 8)} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hdst_off : dstOff = 0x0ed0 + 0x200 * c) (hc : c < 3)
    (hdst0 : (sp + 0x0ed0#64) + ((BitVec.ofNat 64 c) <<< 9) = dst0) (hdst0_eq : dst0 = sp + BitVec.ofNat 64 dstOff)
    (hdst1 : dst0 + 0x0600#64 = dst1) (hdst2 : dst0 + 0x0c00#64 = dst2)
    (hlen0 : bs0.length = 512) (hlen1 : bs1.length = 512) (hlen2 : bs2.length = 512)
    (hrb_sp : rbS.sp = sp) (hrb_x1 : rbS.x1 = BitVec.ofNat 64 (c + 1)) (hrb_x19 : rbS.x19 = 0#64)
    (hrb_x21 : rbS.x21 = sp + 0x7190#64) (hrb_x22 : rbS.x22 = BitVec.ofNat 64 c)
    (hrb_x23 : rbS.x23 = 544#64) (hrb_x24 : rbS.x24 = sp + 0x4410#64)
    (hrb_x26 : rbS.x26 = sp + 0x2110#64) (hrb_x27 : rbS.x27 = sp + 0x6cf0#64)
    (hrb_x28 : rbS.x28 = pl.atomAddr keccakRcAtom.id) (hrb_x29 : rbS.x29 = sp + 0x7550#64)
    (hcont : ∀ rbB : MachineRegs,
      rbB.sp = sp → rbB.x1 = BitVec.ofNat 64 (c + 1) → rbB.x21 = sp + 0x7190#64 → rbB.x23 = 544#64 →
      rbB.x24 = sp + 0x4410#64 → rbB.x26 = sp + 0x2110#64 → rbB.x27 = sp + 0x6cf0#64 →
      rbB.x28 = pl.atomAddr keccakRcAtom.id → rbB.x29 = sp + 0x7550#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02bc#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbB ∗ StackBelow sp remCap ∗
          ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗ kpConstLowSlots sp ∗
          ptsTo dst0 .full bs0 ∗ ptsTo dst1 .full bs1 ∗ ptsTo dst2 .full bs2 ∗
          ptsTo (sp + 0x4420#64) .full bs0 ∗ ptsTo (sp + 0x4620#64) .full bs1 ∗ ptsTo (sp + 0x4820#64) .full bs2 ∗
          ptsToUninit (sp + 0x2730#64) 520 ∗ ptsToUninit (sp + 0x6cf0#64) 520 ∗ ptsToUninit (sp + 0x4a20#64) 8 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x337c#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rbS ∗ StackBelow sp remCap ∗
        ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
        kpConstLowSlots sp ∗
        ptsToUninit dst0 512 ∗ ptsToUninit dst1 512 ∗ ptsToUninit dst2 512 ∗
        ptsTo (sp + 0x4420#64) .full bs0 ∗ ptsTo (sp + 0x4620#64) .full bs1 ∗
        ptsTo (sp + 0x4820#64) .full bs2 ∗
        ptsToUninit (sp + 0x2730#64) 520 ∗ ptsToUninit (sp + 0x6cf0#64) 520 ∗
        ptsToUninit (sp + 0x4a20#64) 8 ∗ Rest) post := by
  rcases rbS with ⟨_, x1S, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x19S, _, x21S, x22S,
    x23S, x24S, _, x26S, x27S, x28S, x29S, _, spS, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only at hrb_sp hrb_x1 hrb_x19 hrb_x21 hrb_x22 hrb_x23 hrb_x24 hrb_x26 hrb_x27 hrb_x28 hrb_x29
  subst spS x1S x19S x21S x22S x23S x24S x26S x27S x28S x29S
  have hb_2738 := sp_off_bnd hsp_bnd 0x2738 512 (by decide)
  have hb_2730 := sp_off_bnd hsp_bnd 0x2730 520 (by decide)
  have hb_6cf0 := sp_off_bnd hsp_bnd 0x6cf0 520 (by decide)
  have hb_6cf8 := sp_off_bnd hsp_bnd 0x6cf8 512 (by decide)
  have hb_4420 := sp_off_bnd hsp_bnd 0x4420 512 (by decide)
  have hb_4620 := sp_off_bnd hsp_bnd 0x4620 512 (by decide)
  have hb_4820 := sp_off_bnd hsp_bnd 0x4820 512 (by decide)
  have hb_dst0 : dst0.toNat + 512 ≤ 2 ^ 64 := by
    rw [hdst0_eq]; exact sp_off_bnd hsp_bnd dstOff 512 (by omega)
  have hb_dst1 : dst1.toNat + 512 ≤ 2 ^ 64 := by
    rw [← hdst1, hdst0_eq, show (sp + BitVec.ofNat 64 dstOff) + 0x0600#64 =
      sp + BitVec.ofNat 64 (dstOff + 0x0600) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact sp_off_bnd hsp_bnd (dstOff + 0x0600) 512 (by omega)
  have hb_dst2 : dst2.toNat + 512 ≤ 2 ^ 64 := by
    rw [← hdst2, hdst0_eq, show (sp + BitVec.ofNat 64 dstOff) + 0x0c00#64 =
      sp + BitVec.ofNat 64 (dstOff + 0x0c00) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact sp_off_bnd hsp_bnd (dstOff + 0x0c00) 512 (by omega)
  rw [uninit_split_at sp 0x2730 8 512]; dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  kp_pull_fast (ptsToUninit (sp + 0x2730#64) 8)
  refine Reaches.materialize_uninit (sp + 0x2730#64) 8 fun h8 hh8 => ?_
  have hm38 : (ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
      ptsTo (sp + 0x0040#64) .full (leBytes64 (sp + 0x4420#64))) =
      ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64) ++ leBytes64 (sp + 0x4420#64)) := by
    simpa [AtomSep.Pure.leBytes64_length] using
      ptsTo_merge_at (base := sp) (off := 0x0038) (dq := .full)
        (bs1 := leBytes64 (sp + 0x0ed0#64)) (bs2 := leBytes64 (sp + 0x4420#64)) (by simp)
  unfold kpConstLowSlots
  kp_pull_fast (ptsTo (sp + 0x0038#64) .full _ ∗ ptsTo (sp + 0x0040#64) .full _)
  rw [hm38]
  kp_with_sub (cal_ldp337c pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x337c#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x337c#64)).atomAddr (subAtom 390 ldp337cBytes).id from rfl]
  sym_step
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [shift_end pl 390 0x337c 4 0x3380 ldp337cBytes rfl]
  kp_pull_fast (ptsTo (sp + 0x0038#64) .full _)
  rw [← hm38]
  -- Row 0 (`+0x3380 .. +0x33d4`): 3 × `bl memcpy`
  kp_sub_steps to 0x33a0
  simp only [add_eq_hadd, hadd_2730 sp, hadd_2738 sp, hdst0,
    show (0#64 : BitVec 64) + 1#64 = 1#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 512#64) = 512#64 from rfl]
  kp_memcpy_win 0x33a0 512 (sp + 0x2738#64) (sp + 0x4420#64) hpl hpl.ven_33a0 hsp16 hlen0 hb_2738 hb_4420
  have hm2730_0 : (ptsTo (sp + 0x2730#64) .full h8 ∗ ptsTo (sp + 0x2738#64) .full bs0) =
      ptsTo (sp + 0x2730#64) .full (h8 ++ bs0) := by
    simpa [hh8] using ptsTo_merge_at (base := sp) (off := 0x2730) (dq := .full) (bs1 := h8) (bs2 := bs0) (by omega)
  have hlen_h8_0 : (h8 ++ bs0).length = 520 := by simp [hh8, hlen0]
  kp_pull_fast (ptsTo (sp + 0x2730#64) .full h8 ∗ ptsTo (sp + 0x2738#64) .full bs0); rw [hm2730_0]
  kp_sub_steps to 0x33b8
  simp only [add_eq_hadd, hadd_6cf0 sp, hadd_2730 sp,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 520#64) = 520#64 from rfl]
  kp_memcpy_win 0x33b8 520 (sp + 0x6cf0#64) (sp + 0x2730#64) hpl hpl.ven_33b8 hsp16 hlen_h8_0 hb_6cf0 hb_2730
  have hm6cf0_0 : (ptsTo (sp + 0x6cf0#64) .full h8 ∗ ptsTo (sp + 0x6cf8#64) .full bs0) =
      ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs0) := by
    simpa [hh8] using ptsTo_merge_at (base := sp) (off := 0x6cf0) (dq := .full) (bs1 := h8) (bs2 := bs0) (by omega)
  kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs0)); rw [← hm6cf0_0]
  kp_pull_fast (ptsTo (sp + 0x2730#64) .full (h8 ++ bs0)); rw [← hm2730_0]
  kp_pull_fast (ptsTo (sp + 0x2738#64) .full bs0); refine reaches_demote_ptsTo hlen0 ?_
  kp_sub_steps to 0x33d0
  simp only [add_eq_hadd, hadd_6cf0 sp, hadd_6cf8 sp,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 512#64) = 512#64 from rfl]
  kp_memcpy_win 0x33d0 512 dst0 (sp + 0x6cf8#64) hpl hpl.ven_33d0 hsp16 hlen0 hb_dst0 hb_6cf8
  kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full h8 ∗ ptsTo (sp + 0x6cf8#64) .full bs0); rw [hm6cf0_0]
  kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs0)); refine reaches_demote_ptsTo hlen_h8_0 ?_
  -- Row 1 (`+0x33d4 .. +0x3434`): 3 × `bl memcpy`
  kp_sub_steps to 0x33dc
  kp_with_sub (cal_br33dc pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x33dc#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x33dc#64)).atomAddr (subAtom 388 br33dcBytes).id from rfl]
  sym_branch hbr25
  · exfalso; change (1#64 == 3#64) = true at hbr25; exact absurd hbr25 (by decide)
  · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
    rw [shift_end pl 388 0x33dc 4 0x33e0 br33dcBytes rfl]
    kp_with_sub (cal_mem33e0 pl)
    rw [show pl.atomAddr generateKeypairAtom.id + 0x33e0#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x33e0#64)).atomAddr (subAtom 392 mem33e0Bytes).id from rfl]
    ntt768_chunk_steps (latch := false) to 0x20
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
    rw [shift_end pl 392 0x33e0 0x20 0x3400 mem33e0Bytes rfl]
    simp only [add_eq_hadd, hadd_2730 sp, hadd_2738 sp,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 512#64) = 512#64 from rfl]
    kp_memcpy_win 0x3400 512 (sp + 0x2738#64) (sp + 0x4620#64) hpl hpl.ven_3400 hsp16 hlen1 hb_2738 hb_4620
    have hm2730_1 : (ptsTo (sp + 0x2730#64) .full h8 ∗ ptsTo (sp + 0x2738#64) .full bs1) =
        ptsTo (sp + 0x2730#64) .full (h8 ++ bs1) := by
      simpa [hh8] using ptsTo_merge_at (base := sp) (off := 0x2730) (dq := .full) (bs1 := h8) (bs2 := bs1) (by omega)
    have hlen_h8_1 : (h8 ++ bs1).length = 520 := by simp [hh8, hlen1]
    kp_pull_fast (ptsTo (sp + 0x2730#64) .full h8 ∗ ptsTo (sp + 0x2738#64) .full bs1); rw [hm2730_1]
    kp_sub_steps to 0x3418
    simp only [add_eq_hadd, hadd_6cf0 sp, hadd_2730 sp,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 520#64) = 520#64 from rfl]
    kp_memcpy_win 0x3418 520 (sp + 0x6cf0#64) (sp + 0x2730#64) hpl hpl.ven_3418 hsp16 hlen_h8_1 hb_6cf0 hb_2730
    have hm6cf0_1 : (ptsTo (sp + 0x6cf0#64) .full h8 ∗ ptsTo (sp + 0x6cf8#64) .full bs1) =
        ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs1) := by
      simpa [hh8] using ptsTo_merge_at (base := sp) (off := 0x6cf0) (dq := .full) (bs1 := h8) (bs2 := bs1) (by omega)
    kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs1)); rw [← hm6cf0_1]
    kp_pull_fast (ptsTo (sp + 0x2730#64) .full (h8 ++ bs1)); rw [← hm2730_1]
    kp_pull_fast (ptsTo (sp + 0x2738#64) .full bs1); refine reaches_demote_ptsTo hlen1 ?_
    kp_sub_steps to 0x3430
    simp only [add_eq_hadd, hadd_6cf0 sp, hadd_6cf8 sp, hdst1,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 512#64) = 512#64 from rfl]
    kp_memcpy_win 0x3430 512 dst1 (sp + 0x6cf8#64) hpl hpl.ven_3430 hsp16 hlen1 hb_dst1 hb_6cf8
    kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full h8 ∗ ptsTo (sp + 0x6cf8#64) .full bs1); rw [hm6cf0_1]
    kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs1)); refine reaches_demote_ptsTo hlen_h8_1 ?_
    kp_pull_fast (ptsTo (sp + 0x4a20#64) .full _); refine reaches_demote_ptsTo (n := 8) rfl ?_
    -- Row 2 (`+0x3434 .. +0x3498 -> +0x02bc`): 3 × `bl memcpy` + unconditional `b +0x02bc`
    kp_sub_steps to 0x3438
    kp_with_sub (cal_st3438 pl)
    rw [show pl.atomAddr generateKeypairAtom.id + 0x3438#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3438#64)).atomAddr (subAtom 389 st3438Bytes).id from rfl]
    sym_step
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
    rw [shift_end pl 389 0x3438 4 0x343c st3438Bytes rfl]
    kp_with_sub (cal_mem343c pl)
    rw [show pl.atomAddr generateKeypairAtom.id + 0x343c#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x343c#64)).atomAddr (subAtom 393 mem343cBytes).id from rfl]
    ntt768_chunk_steps (latch := false) to 0x24
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
    rw [shift_end pl 393 0x343c 0x24 0x3460 mem343cBytes rfl]
    simp only [add_eq_hadd, hadd_2730 sp, hadd_2738 sp, hadd_4410 sp, hadd_4820 sp,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 512#64) = 512#64 from rfl]
    kp_memcpy_win 0x3460 512 (sp + 0x2738#64) (sp + 0x4820#64) hpl hpl.ven_3460 hsp16 hlen2 hb_2738 hb_4820
    have hm2730_2 : (ptsTo (sp + 0x2730#64) .full h8 ∗ ptsTo (sp + 0x2738#64) .full bs2) =
        ptsTo (sp + 0x2730#64) .full (h8 ++ bs2) := by
      simpa [hh8] using ptsTo_merge_at (base := sp) (off := 0x2730) (dq := .full) (bs1 := h8) (bs2 := bs2) (by omega)
    have hlen_h8_2 : (h8 ++ bs2).length = 520 := by simp [hh8, hlen2]
    kp_pull_fast (ptsTo (sp + 0x2730#64) .full h8 ∗ ptsTo (sp + 0x2738#64) .full bs2); rw [hm2730_2]
    kp_sub_steps to 0x3478
    simp only [add_eq_hadd, hadd_6cf0 sp, hadd_2730 sp,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 520#64) = 520#64 from rfl]
    kp_memcpy_win 0x3478 520 (sp + 0x6cf0#64) (sp + 0x2730#64) hpl hpl.ven_3478 hsp16 hlen_h8_2 hb_6cf0 hb_2730
    have hm6cf0_2 : (ptsTo (sp + 0x6cf0#64) .full h8 ∗ ptsTo (sp + 0x6cf8#64) .full bs2) =
        ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs2) := by
      simpa [hh8] using ptsTo_merge_at (base := sp) (off := 0x6cf0) (dq := .full) (bs1 := h8) (bs2 := bs2) (by omega)
    kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs2)); rw [← hm6cf0_2]
    kp_pull_fast (ptsTo (sp + 0x2730#64) .full (h8 ++ bs2)); refine reaches_demote_ptsTo hlen_h8_2 ?_
    kp_sub_steps to 0x3490
    simp only [add_eq_hadd, hadd_6cf0 sp, hadd_6cf8 sp, hdst2,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 512#64) = 512#64 from rfl]
    kp_memcpy_win 0x3490 512 dst2 (sp + 0x6cf8#64) hpl hpl.ven_3490 hsp16 hlen2 hb_dst2 hb_6cf8
    kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full h8 ∗ ptsTo (sp + 0x6cf8#64) .full bs2); rw [hm6cf0_2]
    kp_pull_fast (ptsTo (sp + 0x6cf0#64) .full (h8 ++ bs2)); refine reaches_demote_ptsTo hlen_h8_2 ?_
    kp_pull_fast (ptsTo (sp + 0x4a20#64) .full _); refine reaches_demote_ptsTo (n := 8) rfl ?_
    kp_sub_steps to 0x3498
    kp_with_sub (cal_b3498 pl)
    rw [show pl.atomAddr generateKeypairAtom.id + 0x3498#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3498#64)).atomAddr (subAtom 391 b3498Bytes).id from rfl]
    sym_step
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
    rw [show (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3498#64)).atomAddr (subAtom 391 b3498Bytes).id -
        0x31dc#64 = pl.atomAddr generateKeypairAtom.id + 0x02bc#64 by
      change (pl.atomAddr generateKeypairAtom.id + 0x3498#64) - 0x31dc#64 = _
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    kp_pull_fast (FromSeedLoadedCtx pl ∗ regsOwn _); rw [AtomSep.sepConj_assoc]
    refine bind_regs fun rbB hrbB => ?_
    have hcB := hcont rbB (by rw [hrbB]) (by rw [hrbB]) (by rw [hrbB]) (by rw [hrbB])
      (by rw [hrbB]) (by rw [hrbB]) (by rw [hrbB]) (by rw [hrbB]) (by rw [hrbB])
    unfold kpConstLowSlots at hcB
    exact Reaches.mono_pre (by kp_perm_fast) hcB

/-! ## 4. Full Single-Column Step (`step_kp_col_full`, `+0x02d0 -> +0x02d0 ∨ +0x349c`) -/

private def backEdgeBytes : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x02bc 0x14
private theorem cal_backEdge (pl : LinkPlacement) : FromSeedLoadedCtx pl ⊢ CodeAtomLoaded (subAtom 387 backEdgeBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x02bc#64)) := (ctx_genKp pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 387) (start := 0x02bc) (len := 0x14) rfl (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega) (by decide))

theorem step_kp_backedge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbB : MachineRegs) {sp : BitVec 64} {c : Nat} {Q : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (hc : c < 3)
    (hrb_sp : rbB.sp = sp) (hrb_x1 : rbB.x1 = BitVec.ofNat 64 (c + 1))
    (hrb_x21 : rbB.x21 = sp + 0x7190#64) (hrb_x23 : rbB.x23 = 544#64)
    (hrb_x24 : rbB.x24 = sp + 0x4410#64) (hrb_x26 : rbB.x26 = sp + 0x2110#64)
    (hrb_x27 : rbB.x27 = sp + 0x6cf0#64) (hrb_x28 : rbB.x28 = pl.atomAddr keccakRcAtom.id)
    (hrb_x29 : rbB.x29 = sp + 0x7550#64)
    (hnext : c < 2 → ∀ rbN : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbN pl sp (BitVec.ofNat 64 (c + 1))) ∗ kpConstLowSlots sp ∗ Q) post)
    (hexit : c = 2 → ∀ rbE : MachineRegs,
      rbE.sp = sp → rbE.x29 = sp + 0x7550#64 → rbE.x26 = sp + 0x2110#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x349c#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbE ∗ kpConstLowSlots sp ∗ Q) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02bc#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rbB ∗ kpConstLowSlots sp ∗ Q) post := by
  rcases rbB with ⟨_, x1B, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x21B, _,
    x23B, x24B, _, x26B, x27B, x28B, x29B, _, spB, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only at hrb_sp hrb_x1 hrb_x21 hrb_x23 hrb_x24 hrb_x26 hrb_x27 hrb_x28 hrb_x29
  subst spB x1B x21B x23B x24B x26B x27B x28B x29B
  unfold kpConstLowSlots; kp_with_sub (cal_backEdge pl)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x02bc#64 =
    (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x02bc#64)).atomAddr (subAtom 387 backEdgeBytes).id from rfl]
  kp_focus_offs_ext sp [0x48, 0x88]
  intro R_be hR_be; ntt768_chunk_steps (latch := false) to 0x10
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · sym_branch hbr
    · exfalso; change (1#64 == 3#64) = true at hbr; exact absurd hbr (by decide)
    · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_be
      rw [shift_end pl 387 0x02bc 0x14 0x02d0 backEdgeBytes rfl]; grab_regs_own rbN
      have hcN := hnext (by decide) rbN; unfold kpConstLowSlots at hcN
      have hreg : rbN = kpOuterRegs rbN pl sp 1#64 := by
        subst rbN; dsimp only [kpOuterRegs]; simp only [BitVec.add_assoc]; rfl
      rw [← hreg] at hcN; exact Reaches.mono_pre (by kp_perm_fast) hcN
  · sym_branch hbr
    · exfalso; change (2#64 == 3#64) = true at hbr; exact absurd hbr (by decide)
    · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_be
      rw [shift_end pl 387 0x02bc 0x14 0x02d0 backEdgeBytes rfl]; grab_regs_own rbN
      have hcN := hnext (by decide) rbN; unfold kpConstLowSlots at hcN
      have hreg : rbN = kpOuterRegs rbN pl sp 2#64 := by
        subst rbN; dsimp only [kpOuterRegs]; simp only [BitVec.add_assoc]; rfl
      rw [← hreg] at hcN; exact Reaches.mono_pre (by kp_perm_fast) hcN
  · sym_branch hbr
    · refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_; sponge_unfocus hR_be
      rw [shift_end pl 387 0x02bc 0x31e0 0x349c backEdgeBytes rfl]; grab_regs_own rbE
      have hcE := hexit rfl rbE (by subst rbE; rfl) (by subst rbE; rfl) (by subst rbE; rfl)
      unfold kpConstLowSlots at hcE; exact Reaches.mono_pre (by kp_perm_fast) hcE
    · exfalso; change (3#64 == 3#64) = false at hbr; exact absurd hbr (by decide)

private theorem step_kp_col_full {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (rbP : MachineRegs) {sp dst0 dst1 dst2 : BitVec 64}
    {remCap c dstOff : Nat} {rho : List (BitVec 8)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hc : c < 3) (hrho : rho.length = 32) (hterm : Shake128MatrixTerminates rho 3)
    (hdst_off : dstOff = 0x0ed0 + 0x200 * c)
    (hdst0 : (sp + 0x0ed0#64) + ((BitVec.ofNat 64 c) <<< 9) = dst0)
    (hdst0_eq : dst0 = sp + BitVec.ofNat 64 dstOff)
    (hdst1 : dst0 + 0x0600#64 = dst1) (hdst2 : dst0 + 0x0c00#64 = dst2)
    (hnext : c < 2 → ∀ (rbN : MachineRegs) (p0 p1 p2 : Poly16),
      PolyBounded16 3328 p0 → PolyRepresents p0 (((sampleMatrixWith sampleNtt 3 rho true).getD 0 #[]).getD c zeroPoly) →
      PolyBounded16 3328 p1 → PolyRepresents p1 (((sampleMatrixWith sampleNtt 3 rho true).getD 1 #[]).getD c zeroPoly) →
      PolyBounded16 3328 p2 → PolyRepresents p2 (((sampleMatrixWith sampleNtt 3 rho true).getD 2 #[]).getD c zeroPoly) →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbN pl sp (BitVec.ofNat 64 (c + 1))) ∗
          StackBelow sp remCap ∗ ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
          kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
          ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
          ptsTo dst0 .full (poly32Bytes (PolyVec128 p0)) ∗
          ptsTo dst1 .full (poly32Bytes (PolyVec128 p1)) ∗
          ptsTo dst2 .full (poly32Bytes (PolyVec128 p2)) ∗
          ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
          ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x6ee8#64) 0x10 ∗
          ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗ Q) post)
    (hexit : c = 2 → ∀ (rbE : MachineRegs) (p0 p1 p2 : Poly16),
      rbE.sp = sp → rbE.x29 = sp + 0x7550#64 → rbE.x26 = sp + 0x2110#64 →
      PolyBounded16 3328 p0 → PolyRepresents p0 (((sampleMatrixWith sampleNtt 3 rho true).getD 0 #[]).getD c zeroPoly) →
      PolyBounded16 3328 p1 → PolyRepresents p1 (((sampleMatrixWith sampleNtt 3 rho true).getD 1 #[]).getD c zeroPoly) →
      PolyBounded16 3328 p2 → PolyRepresents p2 (((sampleMatrixWith sampleNtt 3 rho true).getD 2 #[]).getD c zeroPoly) →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x349c#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbE ∗ StackBelow sp remCap ∗
          ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
          kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
          ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
          ptsTo dst0 .full (poly32Bytes (PolyVec128 p0)) ∗
          ptsTo dst1 .full (poly32Bytes (PolyVec128 p1)) ∗
          ptsTo dst2 .full (poly32Bytes (PolyVec128 p2)) ∗
          ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
          ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x6ee8#64) 0x10 ∗
          ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
      (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp (BitVec.ofNat 64 c)) ∗
        StackBelow sp remCap ∗ ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64)) ∗
        kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
        ptsToUninit (sp + 0x0b0#64) 0x0d0 ∗ ptsToUninit (sp + 0x1d0#64) 0x700 ∗
        ptsToUninit dst0 512 ∗ ptsToUninit dst1 512 ∗ ptsToUninit dst2 512 ∗
        ptsToUninit (sp + 0x2730#64) 0x5e8 ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
        ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x6ee8#64) 0x10 ∗
        ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗ Q) post := by
  refine reaches_of_entails
    (step_kp_col_to_3068 (remCap := remCap) (Q := ?_) hpl rbP hsp16 hsp_bnd hc hrho hterm
      fun rbDone extraDone hws0 hws1 hws2
          hspD hx1D _ _ hx21D hx22D hx23D hx24D _ hx26D hx27D hx28D hx29D hcl0 hcl1 hcl2 => ?_) ?_
  rotate_right 1; · kp_perm_infer
  obtain ⟨_, hb0, hr0⟩ := sampleMatrixPoly3_of_clamped256 (r := 0) (extra := extraDone) hrho (by decide) hc hcl0
  obtain ⟨_, hb1, hr1⟩ := sampleMatrixPoly3_of_clamped256 (r := 1) (extra := extraDone) hrho (by decide) hc hcl1
  obtain ⟨_, hb2, hr2⟩ := sampleMatrixPoly3_of_clamped256 (r := 2) (extra := extraDone) hrho (by decide) hc hcl2
  let p0 := bytesToPoly16 ((packHalfwordsLE hws0).take 512)
  let p1 := bytesToPoly16 ((packHalfwordsLE hws1).take 512)
  let p2 := bytesToPoly16 ((packHalfwordsLE hws2).take 512)
  kp_free_range sp 0x7190 0x71a8
  rw [uninit_split_at sp 0x7190 16 8]; dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine reaches_of_entails
    (step_kp_shift_vecs (Q := ?_) rbDone hsp16 hspD hx1D hx22D hx26D hx27D hx28D hx29D hx21D hx23D hx24D
      hcl0.1.1 hcl1.1.1 hcl2.1.1 fun rbS hspS hx1S hx19S hx21S hx22S hx23S hx24S hx26S hx27S hx28S hx29S => ?_) ?_
  rotate_right 1; · kp_perm_infer
  have hu2730 := uninit_split_at sp 0x2730 520 992
  have hu6cf0 := (uninit_split_at sp 0x6cf0 0x1f8 0x10).symm
  have hu4a20 := uninit_split_at sp 0x4a20 8 72
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hu2730 hu6cf0 hu4a20
  kp_pull_fast (ptsToUninit (sp + 0x2730#64) 0x5e8); rw [hu2730]
  kp_pull_fast (ptsToUninit (sp + 0x6cf0#64) 0x1f8 ∗ ptsToUninit (sp + 0x6ee8#64) 0x10); rw [hu6cf0]
  kp_pull_fast (ptsToUninit (sp + 0x4a20#64) 80); rw [hu4a20]
  refine reaches_of_entails
    (step_kp_col_memcpy (remCap := remCap) (Rest := ?_) hpl rbS hsp16 hsp_bnd hdst_off hc hdst0 hdst0_eq hdst1 hdst2
      (poly32Bytes_length (PolyVec128 p0)) (poly32Bytes_length (PolyVec128 p1)) (poly32Bytes_length (PolyVec128 p2))
      hspS hx1S hx19S hx21S hx22S hx23S hx24S hx26S hx27S hx28S hx29S
      fun rbB hspB hx1B hx21B hx23B hx24B hx26B hx27B hx28B hx29B => ?_) ?_
  rotate_right 1; · kp_perm_infer
  kp_pull_fast (ptsTo (sp + 0x4420#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x4620#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x4820#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  have hu4410 : ptsToUninit (sp + 0x4410#64) 1632 =
      (ptsToUninit (sp + 0x4410#64) 16 ∗ ptsToUninit (sp + 0x4420#64) 512 ∗
       ptsToUninit (sp + 0x4620#64) 512 ∗ ptsToUninit (sp + 0x4820#64) 512 ∗
       ptsToUninit (sp + 0x4a20#64) 8 ∗ ptsToUninit (sp + 0x4a28#64) 72) := by
    rw [uninit_split_at sp 0x4410 16 1616, uninit_split_at sp 0x4420 512 1104,
        uninit_split_at sp 0x4620 512 592, uninit_split_at sp 0x4820 512 80,
        uninit_split_at sp 0x4a20 8 72]
  kp_pull_fast (ptsToUninit (sp + 0x2730#64) 520 ∗ ptsToUninit (sp + 0x2938#64) 992); rw [← hu2730]
  kp_pull_fast (ptsToUninit (sp + 0x6cf0#64) 520); rw [← hu6cf0]
  refine reaches_of_entails
    (step_kp_backedge (Q := ?_) rbB hsp16 hc hspB hx1B hx21B hx23B hx24B hx26B hx27B hx28B hx29B
      (fun hc2 rbN => Reaches.mono_pre ?_ (hnext hc2 rbN p0 p1 p2 hb0 hr0 hb1 hr1 hb2 hr2))
      (fun hc2 rbE h1 h2 h3 => Reaches.mono_pre ?_ (hexit hc2 rbE p0 p1 p2 h1 h2 h3 hb0 hr0 hb1 hr1 hb2 hr2))) ?_
  rotate_right 1
  · kp_perm_infer
  · rw [hu4410]; kp_perm_loop
  · rw [hu4410]; kp_perm_loop

/-! ## 5. Track A Top-Level Proof (`step_trackA : TrackAContract`, `+0x0044 .. +0x349c`) -/

theorem step_trackA : TrackAContract := by
  intro onExit pl hpl hk dqSeed sp seedPtr outPtr remCap seed hterm rb R post
    hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x0 hrb_x1 hcont
  refine step_kp_init hpl hk hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x0 hrb_x1 fun rbP0 => ?_
  dsimp only
  set g := sha3_512List (seed.toList.take 32 ++ [3#8])
  set rho := g.take 32; set sigma := (g.drop 32).take 32
  have hg_len : g.length = 64 := sha3_512List_length _
  have hrho : rho.length = 32 := by dsimp only [rho]; simp [hg_len]
  have hterm' : Shake128MatrixTerminates rho 3 := hterm
  unfold kpHeaderSep aMat9Sep
  have hu5240 : ptsToUninit (sp + 0x20d0#64) 0x5240 =
      (ptsToUninit (sp + 0x20d0#64) 0x0660 ∗ ptsToUninit (sp + 0x2730#64) 0x05e8 ∗
       ptsToUninit (sp + 0x2d18#64) 0x16f8 ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
       ptsToUninit (sp + 0x4a70#64) 0x2280 ∗ ptsToUninit (sp + 0x6cf0#64) 0x01f8 ∗
       ptsToUninit (sp + 0x6ee8#64) 0x0010 ∗ ptsToUninit (sp + 0x6ef8#64) 0x0298 ∗
       ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8 ∗
       ptsToUninit (sp + 0x71a8#64) 0x0168) := by
    rw [uninit_split_at sp 0x20d0 0x0660 0x4be0, uninit_split_at sp 0x2730 0x05e8 0x45f8,
        uninit_split_at sp 0x2d18 0x16f8 0x2f00, uninit_split_at sp 0x4410 1632 0x28a0,
        uninit_split_at sp 0x4a70 0x2280 0x0620, uninit_split_at sp 0x6cf0 0x01f8 0x0428,
        uninit_split_at sp 0x6ee8 0x0010 0x0418, uninit_split_at sp 0x6ef8 0x0298 0x0180,
        uninit_split_at sp 0x7190 16 0x0170, uninit_split_at sp 0x71a0 8 0x0168]
  kp_pull_fast (ptsToUninit (sp + 0x20d0#64) 0x5240); rw [hu5240]
  kp_pull_fast (ptsTo (sp + 0x0ed0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x10d0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x12d0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x14d0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x16d0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x18d0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x1ad0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x1cd0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  kp_pull_fast (ptsTo (sp + 0x1ed0#64) .full _); refine reaches_demote_ptsTo (poly32Bytes_length _) ?_
  refine reaches_of_entails
    (step_kp_col_full (remCap := remCap) (Q := ?_) (c := 0) (dstOff := 0x0ed0)
      (dst0 := sp + 0x0ed0#64) (dst1 := sp + 0x14d0#64) (dst2 := sp + 0x1ad0#64)
      hpl rbP0 hsp16 hsp_bnd (by decide) hrho hterm' rfl
      (by change (sp + 0x0ed0#64) + 0#64 = _; rw [BitVec.add_zero]) rfl
      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
      (fun _ rbP1 p00 p10 p20 hb00 hr00 hb10 hr10 hb20 hr20 => ?_) (fun h => absurd h (by decide))) ?_
  rotate_right 1; · kp_perm_infer
  refine reaches_of_entails
    (step_kp_col_full (remCap := remCap) (Q := ?_) (c := 1) (dstOff := 0x10d0)
      (dst0 := sp + 0x10d0#64) (dst1 := sp + 0x16d0#64) (dst2 := sp + 0x1cd0#64)
      hpl rbP1 hsp16 hsp_bnd (by decide) hrho hterm' rfl
      (by change (sp + 0x0ed0#64) + 0x200#64 = _; rw [BitVec.add_assoc]; rfl) rfl
      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
      (fun _ rbP2 p01 p11 p21 hb01 hr01 hb11 hr11 hb21 hr21 => ?_) (fun h => absurd h (by decide))) ?_
  rotate_right 1; · kp_perm_infer
  refine reaches_of_entails
    (step_kp_col_full (remCap := remCap) (Q := ?_) (c := 2) (dstOff := 0x12d0)
      (dst0 := sp + 0x12d0#64) (dst1 := sp + 0x18d0#64) (dst2 := sp + 0x1ed0#64)
      hpl rbP2 hsp16 hsp_bnd (by decide) hrho hterm' rfl
      (by change (sp + 0x0ed0#64) + 0x400#64 = _; rw [BitVec.add_assoc]; rfl) rfl
      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
      (fun h => absurd h (by decide))
      (fun _ rbE p02 p12 p22 hspE hfpE hx26E hb02 hr02 hb12 hr12 hb22 hr22 => ?_)) ?_
  rotate_right 1; · kp_perm_infer
  kp_pull_fast (kpConstLowSlots sp); refine reaches_bupd_head (kpConstLowSlots_to_uninit sp) ?_
  kp_pull_fast (kpConstHighSlots sp rho); refine reaches_bupd_head (kpConstHighSlots_to_uninit sp rho) ?_
  have hu0820 : ptsToUninit (sp + 0x00b0#64) 0x0820 =
      (ptsToUninit (sp + 0x00b0#64) 0x00d0 ∗ ptsToUninit (sp + 0x0180#64) 80 ∗
       ptsToUninit (sp + 0x01d0#64) 0x0700) := by
    rw [uninit_split_at sp 0x00b0 0x00d0 0x0750, uninit_split_at sp 0x0180 80 0x0700]
  let aMat16 : Fin 3 → Fin 3 → Poly16 := fun r c =>
    match r.val, c.val with
    | 0, 0 => p00 | 0, 1 => p01 | 0, _ => p02
    | 1, 0 => p10 | 1, 1 => p11 | 1, _ => p12
    | _, 0 => p20 | _, 1 => p21 | _, _ => p22
  have hrep : MatRepresents aMat16 (sampleMatrixWith sampleNtt 3 rho true) := by
    intro ⟨r, hr⟩ ⟨c, hc⟩
    interval_cases r <;> interval_cases c <;>
      first | exact ⟨hb00, hr00⟩ | exact ⟨hb01, hr01⟩ | exact ⟨hb02, hr02⟩
            | exact ⟨hb10, hr10⟩ | exact ⟨hb11, hr11⟩ | exact ⟨hb12, hr12⟩
            | exact ⟨hb20, hr20⟩ | exact ⟨hb21, hr21⟩ | exact ⟨hb22, hr22⟩
  have hcont' := hcont rbE aMat16 hspE hfpE hx26E hrep
  unfold kpHeaderSep aMat9Sep at hcont'; dsimp only [aMat16] at hcont'
  rw [hu0820, hu5240] at hcont'
  exact Reaches.mono_pre (by kp_perm_loop) hcont'

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttLoop
