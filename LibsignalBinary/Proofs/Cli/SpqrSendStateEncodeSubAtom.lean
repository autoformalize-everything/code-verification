/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import GeneratedLean.CliAtoms

/-!
# SPQR State Encoding Sub-Atom `CodeAtomLoaded` Windows (`Cli.SpqrSendStateEncodeSubAtom`)

Extracts pre-verified contiguous `CodeAtom` windows (`0x1004..0x1388`, `0x1388..0x18bc`,
`0x19c4..0x1a3c`, `0x1e6c..0x2434`, `0x2434..0x283c`, `0x283c..0x2df4`) from `spqrSendCoinsAtom`
(`13,748` B) so `sym_steps` and `sym_call` across state encoding run in `O(window)` rather than
`O(spqrSendCoinsAtom.bytes.length)` per instruction in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails Reaches AbiSpec AbiCallOk codeAt
  pers_dup sepConj_elim_left sepConj_elim_right sepConj_mono_left
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.Process (
  withNat withNat_eq fastLenBytes fastLenBytes_eq_length
  fastDropBytes fastDropBytes_eq_drop fastMatchBytes fastMatchBytes_sound
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement CodeAtomLoaded
  codeAt_subslice codeAtomRealizesSlice codeAtomRealizesWords
  relocSiteAt relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt singleRelocRealizesWord
  relaxableAdrpAddAt_mem relaxableGotPairAt_mem
  headWord4 headWord4_drop
  fastRelaxableAdrpAddOpt fastRelaxableGotPairOpt fastRelaxableTlsIePairOpt
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropPbChainAtom dropSliceChainEpochAtom dropStatesAtom encLenChainAtom
  encLenChainEpochAtom encLenChunkedCt1SampledAtom encLenChunkedHeaderSentAtom encLenCt1SentAtom
  encLenCt1SentEkReceivedAtom encLenCt2SentAtom encLenEkSentAtom encLenEkSentCt1ReceivedAtom
  encLenHeaderReceivedAtom encLenHeaderSentAtom encLenKeysUnsampledAtom encLenNoHeaderReceivedAtom
  encLenPolyDecoderAtom encLenPolyEncoderAtom encLenV1StateAtom msgEncAuthenticatorAtom
  msgEncChainParamsAtom msgEncCt1SentAtom msgEncEkSentCt1ReceivedAtom msgEncEpochDirectionAtom
  msgEncPolyDecoderAtom msgEncPolyEncoderAtom ratchetDoReserveAtom ratchetEncodeVarintAtom
  spqrSendCoinsAtom spqrSendCoinsJtAtom
)

/-! ## 1. Shifted `LinkPlacement`, Generic `carveSubAtom`, & Computable Sub-Atom Checker -/

@[expose] def drop8C : List (BitVec 8) → List (BitVec 8)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs => xs
  | _ => []

@[expose] def drop32C (xs : List (BitVec 8)) : List (BitVec 8) :=
  drop8C (drop8C (drop8C (drop8C xs)))

@[expose] def drop256C (xs : List (BitVec 8)) : List (BitVec 8) :=
  drop32C (drop32C (drop32C (drop32C (drop32C (drop32C (drop32C (drop32C xs)))))))

@[expose] def drop1024C (xs : List (BitVec 8)) : List (BitVec 8) :=
  drop256C (drop256C (drop256C (drop256C xs)))

@[expose] def iterDropC (step : List (BitVec 8) → List (BitVec 8)) :
    Nat → List (BitVec 8) → List (BitVec 8)
  | 0, xs => xs
  | n + 1, xs => iterDropC step n (step xs)

@[expose] def fastDropBytesC (n : Nat) (xs : List (BitVec 8)) : List (BitVec 8) :=
  let xs0 := iterDropC drop1024C (n / 1024) xs
  let r0  := n % 1024
  let xs1 := iterDropC drop256C (r0 / 256) xs0
  let r1  := r0 % 256
  let xs2 := iterDropC drop32C (r1 / 32) xs1
  xs2.drop (r1 % 32)

@[expose] def fastTakeAuxC : Nat → List (BitVec 8) → List (BitVec 8) → List (BitVec 8)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, x :: xs, acc => fastTakeAuxC n xs (x :: acc)

@[expose] def fastTakeBytesC (n : Nat) (xs : List (BitVec 8)) : List (BitVec 8) :=
  fastTakeAuxC n xs []

@[expose] def extractWindowRelocs (startOff endOff : Nat) : List RelocSite → List RelocSite
  | [] => []
  | r :: rs =>
    if Nat.ble startOff r.offset && Nat.blt r.offset endOff then
      { r with offset := r.offset - startOff } :: extractWindowRelocs startOff endOff rs
    else
      extractWindowRelocs startOff endOff rs

/-- Carve a contiguous sub-atom `[startOff, startOff + len)` directly from `parent` without
copying hex byte or relocation literals. -/
@[expose] def carveSubAtom (parent : CodeAtom) (unit : String) (startOff len : Nat) : CodeAtom where
  id := { unit, idx := startOff }
  align := 4
  bytes := fastTakeBytesC len (fastDropBytesC startOff parent.bytes)
  relocs := extractWindowRelocs startOff (startOff + len) parent.relocs

@[expose] def shiftAtomAddr (pl : LinkPlacement) (parentId subId : AtomId) (startOff : Nat)
    (id : AtomId) : BitVec 64 :=
  if id == subId then pl.atomAddr parentId + BitVec.ofNat 64 startOff else pl.atomAddr id
@[expose] def shiftVeneerAt (pl : LinkPlacement) (parentId subId : AtomId) (startOff : Nat)
    (id : AtomId) (off : Nat) : Option (BitVec 64) :=
  if id == subId then pl.veneerAt parentId (startOff + off) else pl.veneerAt id off
@[expose] def shiftAtomPl (pl : LinkPlacement) (parentId subId : AtomId) (startOff : Nat) :
    LinkPlacement :=
  { pl with
    atomAddr := shiftAtomAddr pl parentId subId startOff
    veneerAt := shiftVeneerAt pl parentId subId startOff }
theorem shiftAtomPl_atomAddr_self (pl : LinkPlacement) (parentId subId : AtomId) (startOff : Nat) :
    (shiftAtomPl pl parentId subId startOff).atomAddr subId =
      pl.atomAddr parentId + BitVec.ofNat 64 startOff := by
  simp [shiftAtomPl, shiftAtomAddr]
theorem shiftAtomPl_atomAddr_ne (pl : LinkPlacement) (parentId subId id : AtomId)
    (startOff : Nat) (hne : id ≠ subId := by decide) :
    (shiftAtomPl pl parentId subId startOff).atomAddr id = pl.atomAddr id := by
  simp [shiftAtomPl, shiftAtomAddr, hne]
theorem shiftAtomPl_symAddr_apply (pl : LinkPlacement) (parentId subId : AtomId)
    (startOff : Nat) (sym : String) :
    (shiftAtomPl pl parentId subId startOff).symAddr sym = pl.symAddr sym := rfl
@[simp] theorem shiftAtomPl_symAddr (pl : LinkPlacement) (parentId subId : AtomId)
    (startOff : Nat) :
    (shiftAtomPl pl parentId subId startOff).symAddr = pl.symAddr := rfl
@[simp] theorem shiftAtomPl_veneerAt_self (pl : LinkPlacement) (parentId subId : AtomId)
    (startOff off : Nat) :
    (shiftAtomPl pl parentId subId startOff).veneerAt subId off =
      pl.veneerAt parentId (startOff + off) := by
  simp [shiftAtomPl, shiftVeneerAt]
theorem shiftAtomPl_no_veneers {pl : LinkPlacement} {parentId subId : AtomId} {startOff : Nat}
    (h : ∀ id off, pl.veneerAt id off = none) :
    ∀ id off, (shiftAtomPl pl parentId subId startOff).veneerAt id off = none := by
  intro id off; dsimp [shiftAtomPl, shiftVeneerAt]; split <;> exact h _ _
@[expose] def targetNotId (subId : AtomId) : TargetRef → Bool
  | .atom id _ => id != subId
  | .sym _ _ => true
@[expose] def shiftRelocOpt (startOff : Nat) : Option RelocSite → Option RelocSite
  | none => none
  | some r => some { r with offset := r.offset - startOff }
private theorem shiftAtomPl_targetBase {pl : LinkPlacement} {parentId subId : AtomId}
    {startOff : Nat} {t : TargetRef} (h : targetNotId subId t = true) :
    (shiftAtomPl pl parentId subId startOff).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id secOff =>
    simp only [targetNotId, bne_iff_ne, ne_eq] at h
    simp [LinkPlacement.targetBase, shiftAtomPl, shiftAtomAddr, h]
private theorem shiftAtomPl_resolveTarget {pl : LinkPlacement} {parentId subId : AtomId}
    {startOff : Nat} {t : TargetRef} (addend : Int) (h : targetNotId subId t = true) :
    (shiftAtomPl pl parentId subId startOff).resolveTarget t addend =
      pl.resolveTarget t addend := by
  unfold LinkPlacement.resolveTarget
  rw [shiftAtomPl_targetBase h]
private theorem singleRelocRealizesWord_shift {atom subAtom : CodeAtom} {pl : LinkPlacement}
    {startOff subOff : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (ht : targetNotId subAtom.id r.target = true) :
    singleRelocRealizesWord subAtom.id (shiftAtomPl pl atom.id subAtom.id startOff)
      ((pl.atomAddr atom.id + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 subOff)
      subOff w0 wElf { r with offset := r.offset - startOff } =
    singleRelocRealizesWord atom.id pl
      (pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + subOff))
      (startOff + subOff) w0 wElf r := by
  have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 subOff =
      pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + subOff) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have huw : (shiftAtomPl pl atom.id subAtom.id startOff).isUndefWeakTarget r.target =
      pl.isUndefWeakTarget r.target := by cases r.target <;> rfl
  unfold singleRelocRealizesWord
  simp only [shiftAtomPl_resolveTarget r.addend ht, hpc, huw, shiftAtomPl_veneerAt_self]
  rfl
@[expose] def findRelocAt (off : Nat) : List RelocSite → Option RelocSite
  | [] => none
  | r :: rs => if Nat.beq r.offset off then some r else findRelocAt off rs

@[expose] def isRelaxablePairFirstKind : Arm64.Obj.RelocKind → Bool
  | .adrpHi21 | .adrGotPage | .tlsieAdrGottprelPage21 => true
  | _ => false

@[expose] noncomputable def noRelaxablePairAtFast (relocs : List RelocSite) (off : Nat)
    (getWords : Unit → BitVec 32 × BitVec 32) : Bool :=
  match findRelocAt off relocs with
  | none => true
  | some r1 =>
    if !isRelaxablePairFirstKind r1.kind then true
    else
      match findRelocAt (off + 4) relocs with
      | none => true
      | some r2 =>
        let (w0, w1) := getWords ()
        (fastRelaxableAdrpAddOpt (some r1) (some r2) w0 w1).isNone &&
        (fastRelaxableGotPairOpt (some r1) (some r2) w0 w1).isNone &&
        (fastRelaxableTlsIePairOpt (some r1) (some r2) w0 w1).isNone

@[expose] def checkSubRelocsWf (subId : AtomId) (len : Nat) : List RelocSite → Bool
  | [] => true
  | r :: rs =>
    Nat.beq (r.offset % 4) 0 &&
    Nat.ble (r.offset + 4) len &&
    targetNotId subId r.target &&
    checkSubRelocsWf subId len rs

@[expose] def matchWindowRelocs (startOff endOff : Nat) :
    List RelocSite → List RelocSite → Bool
  | [], [] => true
  | [], _ :: _ => false
  | r :: rs, sub =>
    if Nat.ble startOff r.offset && Nat.blt r.offset endOff then
      match sub with
      | [] => false
      | s :: ss =>
        Nat.beq s.offset (r.offset - startOff) &&
        (s.kind == r.kind) &&
        (s.target == r.target) &&
        (s.addend == r.addend) &&
        matchWindowRelocs startOff endOff rs ss
    else
      matchWindowRelocs startOff endOff rs sub

@[expose] def relocsWindowAgree (startOff endOff : Nat)
    (parentRelocs subRelocs : List RelocSite) : Bool :=
  matchWindowRelocs startOff endOff parentRelocs subRelocs ||
  let w := extractWindowRelocs startOff endOff parentRelocs
  w.all (fun r => findRelocAt r.offset subRelocs == findRelocAt r.offset w) &&
  subRelocs.all (fun r => findRelocAt r.offset subRelocs == findRelocAt r.offset w)

@[expose] noncomputable def checkSubBytesAndEnd (atom subAtom : CodeAtom) (len endOff : Nat)
    (tail0 : List (BitVec 8)) : Bool :=
  match fastMatchBytes subAtom.bytes tail0 with
  | none => false
  | some rest =>
    if Nat.beq len 0 then true
    else
      noRelaxablePairAtFast atom.relocs (endOff - 4) fun () =>
        (headWord4 (fastDropBytes (len - 4) subAtom.bytes), headWord4 rest)

@[expose] noncomputable def checkSubCodeAtom (atom subAtom : CodeAtom) (startOff : Nat) : Bool :=
  withNat (fastLenBytes subAtom.bytes) fun len =>
  if !(Nat.beq (Nat.max atom.align 4 % 4) 0 &&
       Nat.beq subAtom.align 4 &&
       Nat.beq (startOff % 4) 0 &&
       Nat.beq (len % 4) 0) then false
  else
    withNat (startOff + len) fun endOff =>
    if !checkSubRelocsWf subAtom.id len subAtom.relocs then false
    else if !relocsWindowAgree startOff endOff atom.relocs subAtom.relocs then false
    else if Nat.beq startOff 0 then
      checkSubBytesAndEnd atom subAtom len endOff atom.bytes
    else
      match fastDropBytes (startOff - 4) atom.bytes with
      | b0 :: b1 :: b2 :: b3 :: tail0 =>
        if !noRelaxablePairAtFast atom.relocs (startOff - 4) (fun () =>
            (headWord4 [b0, b1, b2, b3], headWord4 tail0)) then false
        else checkSubBytesAndEnd atom subAtom len endOff tail0
      | _ => false

private theorem getD_take {α : Type} {xs : List α} {n i : Nat} (d : α) (hi : i < n) :
    (xs.take n).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

private theorem word32OfBytesLE_take (bs : List (BitVec 8)) {n off : Nat} (h : off + 4 ≤ n) :
    Arm64.word32OfBytesLE (bs.take n) off = Arm64.word32OfBytesLE bs off := by
  unfold Arm64.word32OfBytesLE
  rw [getD_take 0#8 (by omega), getD_take 0#8 (by omega),
      getD_take 0#8 (by omega), getD_take 0#8 (by omega)]

private theorem headWord4_cons4 (b0 b1 b2 b3 : BitVec 8) (tail : List (BitVec 8)) :
    headWord4 [b0, b1, b2, b3] = headWord4 (b0 :: b1 :: b2 :: b3 :: tail) := rfl

private theorem findRelocAt_eq (off : Nat) : ∀ rs : List RelocSite,
    findRelocAt off rs = relocSiteAt rs off
  | [] => rfl
  | r :: rs => by
    unfold findRelocAt relocSiteAt List.find?
    have hbeq : Nat.beq r.offset off = (r.offset == off) := rfl
    rw [hbeq]
    cases r.offset == off with
    | true => rfl
    | false => exact findRelocAt_eq off rs

private theorem fastRelaxableAdrpAddOpt_eq_at (atom : CodeAtom) (off : Nat)
    {r1Opt r2Opt : Option RelocSite}
    (hr1 : r1Opt = relocSiteAt atom.relocs off)
    (hr2 : r2Opt = relocSiteAt atom.relocs (off + 4)) :
    fastRelaxableAdrpAddOpt r1Opt r2Opt
      (Arm64.word32OfBytesLE atom.bytes off) (Arm64.word32OfBytesLE atom.bytes (off + 4)) =
    relaxableAdrpAddAt atom off := by
  subst hr1; subst hr2
  unfold fastRelaxableAdrpAddOpt relaxableAdrpAddAt
  cases relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only
    by_cases hk : (r1.kind != .adrpHi21) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (off + 4) <;> rfl

private theorem fastRelaxableGotPairOpt_eq_at (atom : CodeAtom) (off : Nat)
    {r1Opt r2Opt : Option RelocSite}
    (hr1 : r1Opt = relocSiteAt atom.relocs off)
    (hr2 : r2Opt = relocSiteAt atom.relocs (off + 4)) :
    fastRelaxableGotPairOpt r1Opt r2Opt
      (Arm64.word32OfBytesLE atom.bytes off) (Arm64.word32OfBytesLE atom.bytes (off + 4)) =
    relaxableGotPairAt atom off := by
  subst hr1; subst hr2
  unfold fastRelaxableGotPairOpt relaxableGotPairAt
  cases relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only
    by_cases hk : (r1.kind != .adrGotPage || r1.addend != 0) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (off + 4) <;> rfl

private theorem fastRelaxableTlsIePairOpt_eq_at (atom : CodeAtom) (off : Nat)
    {r1Opt r2Opt : Option RelocSite}
    (hr1 : r1Opt = relocSiteAt atom.relocs off)
    (hr2 : r2Opt = relocSiteAt atom.relocs (off + 4)) :
    fastRelaxableTlsIePairOpt r1Opt r2Opt
      (Arm64.word32OfBytesLE atom.bytes off) (Arm64.word32OfBytesLE atom.bytes (off + 4)) =
    relaxableTlsIePairAt atom off := by
  subst hr1; subst hr2
  unfold fastRelaxableTlsIePairOpt relaxableTlsIePairAt
  cases relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only
    by_cases hk : (r1.kind != .tlsieAdrGottprelPage21 || r1.addend != 0) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (off + 4) <;> rfl

private theorem noRelaxablePairAtFast_sound {atom : CodeAtom} {off : Nat}
    {getWords : Unit → BitVec 32 × BitVec 32}
    (hw : getWords () = (Arm64.word32OfBytesLE atom.bytes off, Arm64.word32OfBytesLE atom.bytes (off + 4)))
    (h : noRelaxablePairAtFast atom.relocs off getWords = true) :
    relaxableAdrpAddAt atom off = none ∧
    relaxableGotPairAt atom off = none ∧
    relaxableTlsIePairAt atom off = none := by
  unfold noRelaxablePairAtFast at h
  rw [findRelocAt_eq, findRelocAt_eq] at h
  cases hr1 : relocSiteAt atom.relocs off with
  | none =>
    exact ⟨by unfold relaxableAdrpAddAt; rw [hr1],
           by unfold relaxableGotPairAt; rw [hr1],
           by unfold relaxableTlsIePairAt; rw [hr1]⟩
  | some r1 =>
    rw [hr1] at h; dsimp only at h
    by_cases hk : isRelaxablePairFirstKind r1.kind = true
    · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hr2 : relocSiteAt atom.relocs (off + 4) with
      | none =>
        exact ⟨by unfold relaxableAdrpAddAt; simp [hr1, hr2],
               by unfold relaxableGotPairAt; simp [hr1, hr2],
               by unfold relaxableTlsIePairAt; simp [hr1, hr2]⟩
      | some r2 =>
        rw [hr2, hw] at h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        rw [fastRelaxableAdrpAddOpt_eq_at atom off hr1.symm hr2.symm,
            fastRelaxableGotPairOpt_eq_at atom off hr1.symm hr2.symm,
            fastRelaxableTlsIePairOpt_eq_at atom off hr1.symm hr2.symm] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
    · cases r1k : r1.kind <;> simp [isRelaxablePairFirstKind, r1k] at hk <;>
        exact ⟨by unfold relaxableAdrpAddAt; simp [hr1, r1k],
               by unfold relaxableGotPairAt; simp [hr1, r1k],
               by unfold relaxableTlsIePairAt; simp [hr1, r1k]⟩

private theorem checkSubRelocsWf_sound (subId : AtomId) (len : Nat) :
    ∀ rs : List RelocSite,
      checkSubRelocsWf subId len rs = true →
      rs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) = true ∧
      ∀ r ∈ rs, targetNotId subId r.target = true
  | [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | r :: rs, h => by
    unfold checkSubRelocsWf at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hmod, hle⟩, htgt⟩, hrest⟩
    rcases checkSubRelocsWf_sound subId len rs hrest with ⟨hall, htgt_rest⟩
    refine ⟨?_, ?_⟩
    · simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨hmod, hle⟩, hall⟩
    · intro x hx
      cases hx with
      | head => exact htgt
      | tail _ hmem => exact htgt_rest x hmem

private theorem matchWindowRelocs_sound (startOff endOff : Nat) :
    ∀ (rs sub : List RelocSite),
      matchWindowRelocs startOff endOff rs sub = true →
      sub = extractWindowRelocs startOff endOff rs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | r :: rs, sub, h => by
    unfold matchWindowRelocs at h
    unfold extractWindowRelocs
    by_cases hin : (Nat.ble startOff r.offset && Nat.blt r.offset endOff) = true
    · simp only [hin, ↓reduceIte] at h ⊢
      cases sub with
      | nil => cases h
      | cons s ss =>
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨hoff, hkind⟩, htgt⟩, hadd⟩, hrest⟩
        have hs : s = { r with offset := r.offset - startOff } := by
          cases s; cases r; dsimp only at hoff hkind htgt hadd; subst hoff hkind htgt hadd; rfl
        rw [hs, matchWindowRelocs_sound startOff endOff rs ss hrest]
    · simp only [hin, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact matchWindowRelocs_sound startOff endOff rs sub h

private theorem relocSiteAt_extractWindowRelocs (startOff endOff : Nat) :
    ∀ (rs : List RelocSite) (subOff : Nat),
      startOff + subOff < endOff →
      relocSiteAt (extractWindowRelocs startOff endOff rs) subOff =
        shiftRelocOpt startOff (relocSiteAt rs (startOff + subOff))
  | [], _, _ => rfl
  | r :: rs, subOff, hlt => by
    unfold extractWindowRelocs
    by_cases hin : (Nat.ble startOff r.offset && Nat.blt r.offset endOff) = true
    · simp only [hin, ↓reduceIte]
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hin
      unfold relocSiteAt List.find?
      have hiff : (r.offset - startOff == subOff) = (r.offset == startOff + subOff) := by
        cases h1 : (r.offset - startOff == subOff) <;> cases h2 : (r.offset == startOff + subOff)
        · rfl
        · simp only [beq_iff_eq, beq_eq_false_iff_ne] at h1 h2; omega
        · simp only [beq_iff_eq, beq_eq_false_iff_ne] at h1 h2; omega
        · rfl
      dsimp only
      rw [hiff]
      cases h2 : (r.offset == startOff + subOff) with
      | true => rfl
      | false => exact relocSiteAt_extractWindowRelocs startOff endOff rs subOff hlt
    · simp only [hin, Bool.false_eq_true, ↓reduceIte]
      have hne : (r.offset == startOff + subOff) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        apply hin
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
        omega
      have hfind : relocSiteAt (r :: rs) (startOff + subOff) = relocSiteAt rs (startOff + subOff) := by
        simp [relocSiteAt, List.find?, hne]
      rw [hfind]
      exact relocSiteAt_extractWindowRelocs startOff endOff rs subOff hlt

private theorem relocSiteAt_eq_some_iff_offset {rs : List RelocSite} {off : Nat} {r : RelocSite}
    (h : relocSiteAt rs off = some r) : r ∈ rs ∧ r.offset = off := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hp := List.find?_some h
  exact beq_iff_eq.mp hp

private theorem relocsWindowAgree_sound {startOff len : Nat} {parentRelocs subRelocs : List RelocSite}
    (h : relocsWindowAgree startOff (startOff + len) parentRelocs subRelocs = true) :
    ∀ subOff, subOff < len →
      relocSiteAt subRelocs subOff =
        shiftRelocOpt startOff (relocSiteAt parentRelocs (startOff + subOff)) := by
  unfold relocsWindowAgree at h
  rw [Bool.or_eq_true] at h
  intro subOff hlt
  rw [← relocSiteAt_extractWindowRelocs startOff (startOff + len) parentRelocs subOff (by omega)]
  cases h with
  | inl hm =>
    rw [matchWindowRelocs_sound startOff (startOff + len) parentRelocs subRelocs hm]
  | inr hfb =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, findRelocAt_eq] at hfb
    rcases hfb with ⟨hw, hsub⟩
    cases h1 : relocSiteAt (extractWindowRelocs startOff (startOff + len) parentRelocs) subOff with
    | some r =>
      rcases relocSiteAt_eq_some_iff_offset h1 with ⟨hmem, hoff⟩
      have heq := hw r hmem; rw [hoff, h1] at heq; exact heq
    | none =>
      cases h2 : relocSiteAt subRelocs subOff with
      | none => rfl
      | some r =>
        rcases relocSiteAt_eq_some_iff_offset h2 with ⟨hmem, hoff⟩
        have heq := hsub r hmem; rw [hoff, h1, h2] at heq; cases heq

private theorem word32OfBytesLE_subAtom {atom subAtom : CodeAtom} {startOff len subOff : Nat}
    (hbytes : subAtom.bytes = (atom.bytes.drop startOff).take len)
    (h : subOff + 4 ≤ len) :
    Arm64.word32OfBytesLE subAtom.bytes subOff = Arm64.word32OfBytesLE atom.bytes (startOff + subOff) := by
  rw [hbytes, word32OfBytesLE_take _ h, ← headWord4_drop, List.drop_drop, headWord4_drop]

private theorem relaxableTlsIePairAt_mem {atom : CodeAtom} {off : Nat} {rd : BitVec 32}
    {r1 : RelocSite} (h : relaxableTlsIePairAt atom off = some (rd, r1)) : r1 ∈ atom.relocs := by
  unfold relaxableTlsIePairAt at h
  cases hrel : relocSiteAt atom.relocs off with
  | none => simp [hrel] at h
  | some r =>
    simp only [hrel] at h
    by_cases hk : (r.kind != .tlsieAdrGottprelPage21 || r.addend != 0)
    · simp [hk] at h
    · simp only [hk] at h
      cases hrel2 : relocSiteAt atom.relocs (off + 4) with
      | none => simp [hrel2] at h
      | some r2 =>
        simp only [hrel2] at h
        split at h <;> simp at h
        exact h.2.2 ▸ List.mem_of_find?_eq_some hrel

private theorem relaxableAdrpAddAt_subAtom {atom subAtom : CodeAtom} {startOff len subOff : Nat}
    (hbytes : subAtom.bytes = (atom.bytes.drop startOff).take len)
    (hrel : ∀ o, o < len → relocSiteAt subAtom.relocs o = shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + o)))
    (h : subOff + 8 ≤ len) :
    relaxableAdrpAddAt subAtom subOff =
      (relaxableAdrpAddAt atom (startOff + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - startOff })) := by
  unfold relaxableAdrpAddAt
  rw [hrel subOff (by omega), hrel (subOff + 4) (by omega),
      word32OfBytesLE_subAtom hbytes (by omega),
      word32OfBytesLE_subAtom hbytes (by omega),
      show startOff + (subOff + 4) = startOff + subOff + 4 by omega]
  cases relocSiteAt atom.relocs (startOff + subOff) with
  | none => rfl
  | some r1 =>
    dsimp only [shiftRelocOpt]
    by_cases hk : (r1.kind != .adrpHi21) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (startOff + subOff + 4) with
      | none => rfl
      | some r2 => dsimp only [shiftRelocOpt]; split <;> rfl

private theorem relaxableGotPairAt_subAtom {atom subAtom : CodeAtom} {startOff len subOff : Nat}
    (hbytes : subAtom.bytes = (atom.bytes.drop startOff).take len)
    (hrel : ∀ o, o < len → relocSiteAt subAtom.relocs o = shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + o)))
    (h : subOff + 8 ≤ len) :
    relaxableGotPairAt subAtom subOff =
      (relaxableGotPairAt atom (startOff + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - startOff })) := by
  unfold relaxableGotPairAt
  rw [hrel subOff (by omega), hrel (subOff + 4) (by omega),
      word32OfBytesLE_subAtom hbytes (by omega),
      word32OfBytesLE_subAtom hbytes (by omega),
      show startOff + (subOff + 4) = startOff + subOff + 4 by omega]
  cases relocSiteAt atom.relocs (startOff + subOff) with
  | none => rfl
  | some r1 =>
    dsimp only [shiftRelocOpt]
    by_cases hk : (r1.kind != .adrGotPage || r1.addend != 0) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (startOff + subOff + 4) with
      | none => rfl
      | some r2 => dsimp only [shiftRelocOpt]; split <;> rfl

private theorem relaxableTlsIePairAt_subAtom {atom subAtom : CodeAtom} {startOff len subOff : Nat}
    (hbytes : subAtom.bytes = (atom.bytes.drop startOff).take len)
    (hrel : ∀ o, o < len → relocSiteAt subAtom.relocs o = shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + o)))
    (h : subOff + 8 ≤ len) :
    relaxableTlsIePairAt subAtom subOff =
      (relaxableTlsIePairAt atom (startOff + subOff)).map
        (fun p => (p.1, { p.2 with offset := p.2.offset - startOff })) := by
  unfold relaxableTlsIePairAt
  rw [hrel subOff (by omega), hrel (subOff + 4) (by omega),
      word32OfBytesLE_subAtom hbytes (by omega),
      word32OfBytesLE_subAtom hbytes (by omega),
      show startOff + (subOff + 4) = startOff + subOff + 4 by omega]
  cases relocSiteAt atom.relocs (startOff + subOff) with
  | none => rfl
  | some r1 =>
    dsimp only [shiftRelocOpt]
    by_cases hk : (r1.kind != .tlsieAdrGottprelPage21 || r1.addend != 0) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (startOff + subOff + 4) with
      | none => rfl
      | some r2 => dsimp only [shiftRelocOpt]; split <;> rfl

private theorem checkSubBytesAndEnd_sound {atom subAtom : CodeAtom} {startOff : Nat}
    {tail0 : List (BitVec 8)}
    (htail0 : tail0 = atom.bytes.drop startOff)
    (h : checkSubBytesAndEnd atom subAtom subAtom.bytes.length (startOff + subAtom.bytes.length) tail0 = true) :
    (∃ rest, tail0 = subAtom.bytes ++ rest) ∧
    subAtom.bytes = (atom.bytes.drop startOff).take subAtom.bytes.length ∧
    (4 ≤ subAtom.bytes.length →
      relaxableAdrpAddAt atom (startOff + subAtom.bytes.length - 4) = none ∧
      relaxableGotPairAt atom (startOff + subAtom.bytes.length - 4) = none ∧
      relaxableTlsIePairAt atom (startOff + subAtom.bytes.length - 4) = none) := by
  unfold checkSubBytesAndEnd at h
  cases hm : fastMatchBytes subAtom.bytes tail0 with
  | none => rw [hm] at h; cases h
  | some rest =>
    rw [hm] at h; dsimp only at h
    have happ := fastMatchBytes_sound subAtom.bytes hm
    have hbytes_eq : subAtom.bytes = (atom.bytes.drop startOff).take subAtom.bytes.length := by
      rw [← htail0, happ]; simp
    refine ⟨⟨rest, happ⟩, hbytes_eq, ?_⟩
    intro h4
    have hne0 : Nat.beq subAtom.bytes.length 0 = false := by
      cases hl : subAtom.bytes.length with
      | zero => omega
      | succ _ => rfl
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h
    apply noRelaxablePairAtFast_sound _ h
    have hw0 : headWord4 (fastDropBytes (subAtom.bytes.length - 4) subAtom.bytes) =
        Arm64.word32OfBytesLE atom.bytes (startOff + subAtom.bytes.length - 4) := by
      rw [fastDropBytes_eq_drop, headWord4_drop,
          word32OfBytesLE_subAtom hbytes_eq (by omega)]
      congr 1; omega
    have hrest : rest = atom.bytes.drop (startOff + subAtom.bytes.length - 4 + 4) := by
      have hdrop := congrArg (List.drop subAtom.bytes.length) happ
      rw [List.drop_left, htail0, List.drop_drop] at hdrop
      rw [show startOff + subAtom.bytes.length - 4 + 4 = startOff + subAtom.bytes.length by omega]
      exact hdrop.symm
    have hw1 : headWord4 rest =
        Arm64.word32OfBytesLE atom.bytes (startOff + subAtom.bytes.length - 4 + 4) := by
      rw [hrest, headWord4_drop]
    exact Prod.ext hw0 hw1
private theorem drop_words_prefix {atom : CodeAtom} {pl : LinkPlacement} {base : BitVec 64}
    {slice : List (BitVec 8)} {startOff : Nat}
    (hno_straddle : (!decide (4 ≤ startOff) ||
      ((relaxableAdrpAddAt atom (startOff - 4)).isNone &&
       (relaxableGotPairAt atom (startOff - 4)).isNone &&
       (relaxableTlsIePairAt atom (startOff - 4)).isNone)) = true) :
    ∀ (n cur : Nat),
      cur % 4 = 0 → startOff % 4 = 0 → cur ≤ startOff → startOff ≤ cur + 4 * n →
      codeAtomRealizesWords atom pl base n cur (atom.bytes.drop cur) (slice.drop cur) = true →
      codeAtomRealizesWords atom pl base (n - (startOff - cur) / 4) startOff
        (atom.bytes.drop startOff) (slice.drop startOff) = true
  | n, cur, _, _, hle, _, hwords => by
    by_cases heq : cur = startOff
    · subst heq; simpa using hwords
    · have hlt : cur + 4 ≤ startOff := by omega
      match n with
      | 0 => omega
      | 1 =>
        have hzero : 1 - (startOff - cur) / 4 = 0 := by omega
        rw [hzero]; rfl
      | k' + 2 =>
        unfold codeAtomRealizesWords at hwords; dsimp only at hwords
        cases ha : relaxableAdrpAddAt atom cur with
        | some p =>
          rw [ha] at hwords; dsimp only at hwords
          rw [Bool.and_eq_true, List.drop_drop, List.drop_drop] at hwords
          have hne4 : startOff ≠ cur + 4 := by
            intro he4; have h4 : 4 ≤ startOff := by omega
            have hsub : startOff - 4 = cur := by omega
            simp [h4, hsub, ha] at hno_straddle
          have hrec := drop_words_prefix hno_straddle k' (cur + 8)
            (by omega) (by assumption) (by omega) (by omega) hwords.2
          have hidx : k' + 2 - (startOff - cur) / 4 = k' - (startOff - (cur + 8)) / 4 := by omega
          rwa [hidx]
        | none =>
          rw [ha] at hwords; dsimp only at hwords
          cases hg : relaxableGotPairAt atom cur with
          | some p =>
            rw [hg] at hwords; dsimp only at hwords
            rw [Bool.and_eq_true, List.drop_drop, List.drop_drop] at hwords
            have hne4 : startOff ≠ cur + 4 := by
              intro he4; have h4 : 4 ≤ startOff := by omega
              have hsub : startOff - 4 = cur := by omega
              simp [h4, hsub, hg] at hno_straddle
            have hrec := drop_words_prefix hno_straddle k' (cur + 8)
              (by omega) (by assumption) (by omega) (by omega) hwords.2
            have hidx : k' + 2 - (startOff - cur) / 4 = k' - (startOff - (cur + 8)) / 4 := by omega
            rwa [hidx]
          | none =>
            rw [hg] at hwords; dsimp only at hwords
            cases ht : relaxableTlsIePairAt atom cur with
            | some p =>
              rw [ht] at hwords; dsimp only at hwords
              rw [Bool.and_eq_true, List.drop_drop, List.drop_drop] at hwords
              have hne4 : startOff ≠ cur + 4 := by
                intro he4; have h4 : 4 ≤ startOff := by omega
                have hsub : startOff - 4 = cur := by omega
                simp [h4, hsub, ht] at hno_straddle
              have hrec := drop_words_prefix hno_straddle k' (cur + 8)
                (by omega) (by assumption) (by omega) (by omega) hwords.2
              have hidx : k' + 2 - (startOff - cur) / 4 = k' - (startOff - (cur + 8)) / 4 := by omega
              rwa [hidx]
            | none =>
              rw [ht] at hwords; dsimp only at hwords
              rw [Bool.and_eq_true, List.drop_drop, List.drop_drop] at hwords
              have hrec := drop_words_prefix hno_straddle (k' + 1) (cur + 4)
                (by omega) (by assumption) hlt (by omega) hwords.2
              have hidx : k' + 2 - (startOff - cur) / 4 = k' + 1 - (startOff - (cur + 4)) / 4 := by omega
              rwa [hidx]
termination_by n _ => n
private theorem window_word_ok {atom subAtom : CodeAtom} {pl : LinkPlacement}
    {startOff subOff : Nat} {w0 wElf : BitVec 32}
    (hrel : (relocSiteAt subAtom.relocs subOff ==
      shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + subOff))) = true)
    (htgt : (match relocSiteAt atom.relocs (startOff + subOff) with
      | none => true | some r => targetNotId subAtom.id r.target) = true)
    (hp : (match relocSiteAt atom.relocs (startOff + subOff) with
      | none => wElf == w0
      | some r => singleRelocRealizesWord atom.id pl
          (pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + subOff))
          (startOff + subOff) w0 wElf r) = true) :
    (match relocSiteAt subAtom.relocs subOff with
      | none => wElf == w0
      | some r => singleRelocRealizesWord subAtom.id (shiftAtomPl pl atom.id subAtom.id startOff)
          ((pl.atomAddr atom.id + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 subOff)
          subOff w0 wElf r) = true := by
  rw [beq_iff_eq] at hrel; rw [hrel]
  cases hr : relocSiteAt atom.relocs (startOff + subOff) with
  | none => rw [hr] at hp; simpa [shiftRelocOpt] using hp
  | some r =>
    rw [hr] at hp htgt; dsimp only [shiftRelocOpt]
    rwa [singleRelocRealizesWord_shift htgt]
private theorem take_words_window {atom subAtom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {startOff : Nat}
    (hbytes : subAtom.bytes = (atom.bytes.drop startOff).take subAtom.bytes.length)
    (hrel : ∀ o, o < subAtom.bytes.length →
      relocSiteAt subAtom.relocs o = shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + o)))
    (htgt_all : ∀ r ∈ subAtom.relocs, targetNotId subAtom.id r.target = true)
    (hno_end : 4 ≤ subAtom.bytes.length →
      relaxableAdrpAddAt atom (startOff + subAtom.bytes.length - 4) = none ∧
      relaxableGotPairAt atom (startOff + subAtom.bytes.length - 4) = none ∧
      relaxableTlsIePairAt atom (startOff + subAtom.bytes.length - 4) = none) :
    ∀ (m rem subOff : Nat),
      m ≤ rem →
      subOff + 4 * m = subAtom.bytes.length →
      codeAtomRealizesWords atom pl (pl.atomAddr atom.id) rem (startOff + subOff)
        (atom.bytes.drop (startOff + subOff)) (slice.drop (startOff + subOff)) = true →
      codeAtomRealizesWords subAtom (shiftAtomPl pl atom.id subAtom.id startOff)
        (pl.atomAddr atom.id + BitVec.ofNat 64 startOff) m subOff
        ((atom.bytes.drop (startOff + subOff)).take (4 * m))
        ((slice.drop (startOff + subOff)).take (4 * m)) = true
  | 0, _, _, _, _, _ => rfl
  | 1, rem, subOff, hle, hlen_eq, hp => by
    have hrel_o : (relocSiteAt subAtom.relocs subOff ==
        shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + subOff))) = true :=
      beq_iff_eq.mpr (hrel subOff (by omega))
    have htgt_o : (match relocSiteAt atom.relocs (startOff + subOff) with
        | none => true | some r => targetNotId subAtom.id r.target) = true := by
      cases hr : relocSiteAt atom.relocs (startOff + subOff) with
      | none => rfl
      | some r =>
        have hrS := hrel subOff (by omega)
        rw [hr] at hrS; dsimp only [shiftRelocOpt, relocSiteAt] at hrS
        exact htgt_all { r with offset := r.offset - startOff } (List.mem_of_find?_eq_some hrS)
    unfold codeAtomRealizesWords; dsimp only
    rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega)]
    match rem with
    | 0 => omega
    | 1 => unfold codeAtomRealizesWords at hp; dsimp only at hp; exact window_word_ok hrel_o htgt_o hp
    | r' + 2 =>
      rcases hno_end (by omega) with ⟨ha_none, hg_none, ht_none⟩
      have hend_eq : startOff + subAtom.bytes.length - 4 = startOff + subOff := by omega
      rw [hend_eq] at ha_none hg_none ht_none
      unfold codeAtomRealizesWords at hp; dsimp only at hp
      rw [ha_none, hg_none, ht_none] at hp; dsimp only at hp; rw [Bool.and_eq_true] at hp
      exact window_word_ok hrel_o htgt_o hp.1
  | k' + 2, rem, subOff, hle, hlen_eq, hp => by
    match rem with
    | 0 => omega
    | 1 => omega
    | r' + 2 =>
      unfold codeAtomRealizesWords at hp ⊢; dsimp only at hp ⊢
      rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega)]
      have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 subOff =
          pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + subOff) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha_eq := relaxableAdrpAddAt_subAtom hbytes hrel (subOff := subOff) (by omega)
      have hg_eq := relaxableGotPairAt_subAtom hbytes hrel (subOff := subOff) (by omega)
      have ht_eq := relaxableTlsIePairAt_subAtom hbytes hrel (subOff := subOff) (by omega)
      cases haP : relaxableAdrpAddAt atom (startOff + subOff) with
      | some pP =>
        rcases pP with ⟨rdP, rP⟩
        rw [haP] at ha_eq hp; simp only [Option.map_some] at ha_eq; rw [ha_eq]; dsimp only at hp ⊢
        have htgt : targetNotId subAtom.id rP.target = true :=
          htgt_all { rP with offset := rP.offset - startOff } (relaxableAdrpAddAt_mem ha_eq)
        rw [Bool.and_eq_true] at hp ⊢
        rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega),
            shiftAtomPl_resolveTarget rP.addend htgt, hpc]
        refine ⟨hp.1, ?_⟩
        rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
        rw [List.drop_drop, List.drop_drop] at hp
        have hm8 : 4 * (k' + 2) - 8 = 4 * k' := by omega
        have hoff8 : startOff + subOff + 8 = startOff + (subOff + 8) := by omega
        rw [hm8, hoff8]; rw [hoff8] at hp
        exact take_words_window hbytes hrel htgt_all hno_end k' r' (subOff + 8) (by omega) (by omega) hp.2
      | none =>
        rw [haP] at ha_eq hp; simp only [Option.map_none] at ha_eq; rw [ha_eq]; dsimp only at hp ⊢
        cases hgP : relaxableGotPairAt atom (startOff + subOff) with
        | some pP =>
          rcases pP with ⟨rdP, rP⟩
          rw [hgP] at hg_eq hp; simp only [Option.map_some] at hg_eq; rw [hg_eq]; dsimp only at hp ⊢
          have htgt : targetNotId subAtom.id rP.target = true :=
            htgt_all { rP with offset := rP.offset - startOff } (relaxableGotPairAt_mem hg_eq)
          rw [Bool.and_eq_true] at hp ⊢
          rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega),
              shiftAtomPl_targetBase htgt, hpc]
          refine ⟨hp.1, ?_⟩
          rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
          rw [List.drop_drop, List.drop_drop] at hp
          have hm8 : 4 * (k' + 2) - 8 = 4 * k' := by omega
          have hoff8 : startOff + subOff + 8 = startOff + (subOff + 8) := by omega
          rw [hm8, hoff8]; rw [hoff8] at hp
          exact take_words_window hbytes hrel htgt_all hno_end k' r' (subOff + 8) (by omega) (by omega) hp.2
        | none =>
          rw [hgP] at hg_eq hp; simp only [Option.map_none] at hg_eq; rw [hg_eq]; dsimp only at hp ⊢
          cases htP : relaxableTlsIePairAt atom (startOff + subOff) with
          | some pP =>
            rcases pP with ⟨rdP, rP⟩
            rw [htP] at ht_eq hp; simp only [Option.map_some] at ht_eq; rw [ht_eq]; dsimp only at hp ⊢
            have htgt : targetNotId subAtom.id rP.target = true :=
              htgt_all { rP with offset := rP.offset - startOff } (relaxableTlsIePairAt_mem ht_eq)
            rw [Bool.and_eq_true] at hp ⊢
            rw [word32OfBytesLE_take _ (by omega), word32OfBytesLE_take _ (by omega),
                shiftAtomPl_targetBase htgt, hpc]
            refine ⟨hp.1, ?_⟩
            rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
            rw [List.drop_drop, List.drop_drop] at hp
            have hm8 : 4 * (k' + 2) - 8 = 4 * k' := by omega
            have hoff8 : startOff + subOff + 8 = startOff + (subOff + 8) := by omega
            rw [hm8, hoff8]; rw [hoff8] at hp
            exact take_words_window hbytes hrel htgt_all hno_end k' r' (subOff + 8) (by omega) (by omega) hp.2
          | none =>
            rw [htP] at ht_eq hp; simp only [Option.map_none] at ht_eq; rw [ht_eq]; dsimp only at hp ⊢
            have hrel_o : (relocSiteAt subAtom.relocs subOff ==
                shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + subOff))) = true :=
              beq_iff_eq.mpr (hrel subOff (by omega))
            have htgt_o : (match relocSiteAt atom.relocs (startOff + subOff) with
                | none => true | some r => targetNotId subAtom.id r.target) = true := by
              cases hr : relocSiteAt atom.relocs (startOff + subOff) with
              | none => rfl
              | some r =>
                have hrS := hrel subOff (by omega)
                rw [hr] at hrS; dsimp only [shiftRelocOpt, relocSiteAt] at hrS
                exact htgt_all { r with offset := r.offset - startOff } (List.mem_of_find?_eq_some hrS)
            rw [Bool.and_eq_true] at hp ⊢
            refine ⟨window_word_ok hrel_o htgt_o hp.1, ?_⟩
            rw [List.drop_take, List.drop_take, List.drop_drop, List.drop_drop]
            rw [List.drop_drop, List.drop_drop] at hp
            have hm4 : 4 * (k' + 2) - 4 = 4 * (k' + 1) := by omega
            have hoff4 : startOff + subOff + 4 = startOff + (subOff + 4) := by omega
            rw [hm4, hoff4]; rw [hoff4] at hp
            exact take_words_window hbytes hrel htgt_all hno_end (k' + 1) (r' + 1) (subOff + 4) (by omega) (by omega) hp.2

private theorem checkSubCodeAtom_sound {atom subAtom : CodeAtom} {startOff : Nat}
    (hok : checkSubCodeAtom atom subAtom startOff = true) :
    Nat.max atom.align 4 % 4 = 0 ∧
    subAtom.align = 4 ∧
    startOff % 4 = 0 ∧
    subAtom.bytes.length % 4 = 0 ∧
    startOff + subAtom.bytes.length ≤ atom.bytes.length ∧
    subAtom.bytes = (atom.bytes.drop startOff).take subAtom.bytes.length ∧
    subAtom.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ subAtom.bytes.length)) = true ∧
    (∀ r ∈ subAtom.relocs, targetNotId subAtom.id r.target = true) ∧
    (∀ o, o < subAtom.bytes.length →
      relocSiteAt subAtom.relocs o = shiftRelocOpt startOff (relocSiteAt atom.relocs (startOff + o))) ∧
    ((!decide (4 ≤ startOff) ||
      ((relaxableAdrpAddAt atom (startOff - 4)).isNone &&
       (relaxableGotPairAt atom (startOff - 4)).isNone &&
       (relaxableTlsIePairAt atom (startOff - 4)).isNone)) = true) ∧
    (4 ≤ subAtom.bytes.length →
      relaxableAdrpAddAt atom (startOff + subAtom.bytes.length - 4) = none ∧
      relaxableGotPairAt atom (startOff + subAtom.bytes.length - 4) = none ∧
      relaxableTlsIePairAt atom (startOff + subAtom.bytes.length - 4) = none) := by
  unfold checkSubCodeAtom at hok
  simp only [withNat_eq, fastLenBytes_eq_length] at hok
  split at hok
  · cases hok
  · rename_i halign
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
      Nat.beq_eq] at halign
    rcases halign with ⟨⟨⟨hal_par, hal_sub⟩, hst4⟩, hlen4⟩
    split at hok
    · cases hok
    · rename_i hwf_n
      have hwf : checkSubRelocsWf subAtom.id subAtom.bytes.length subAtom.relocs = true := by
        cases h : checkSubRelocsWf subAtom.id subAtom.bytes.length subAtom.relocs <;> simp_all
      rcases checkSubRelocsWf_sound subAtom.id subAtom.bytes.length subAtom.relocs hwf with
        ⟨hrel_all, htgt_all⟩
      split at hok
      · cases hok
      · rename_i hag_n
        have hag : relocsWindowAgree startOff (startOff + subAtom.bytes.length) atom.relocs subAtom.relocs = true := by
          cases h : relocsWindowAgree startOff (startOff + subAtom.bytes.length) atom.relocs subAtom.relocs <;> simp_all
        have hrel_agree := relocsWindowAgree_sound hag
        split at hok
        · rename_i hst0
          have hstart0 : startOff = 0 := Nat.beq_eq.mp hst0
          subst hstart0
          rcases checkSubBytesAndEnd_sound (startOff := 0) rfl hok with ⟨⟨rest, happ⟩, hbytes_eq, hno_end⟩
          have hsub_bnd : 0 + subAtom.bytes.length ≤ atom.bytes.length := by
            simp only [List.drop_zero] at happ
            rw [happ, List.length_append]; omega
          exact ⟨hal_par, hal_sub, hst4, hlen4, hsub_bnd, hbytes_eq,
                 hrel_all, htgt_all, hrel_agree, rfl, hno_end⟩
        · rename_i hst_ne0
          have hst_ge4 : 4 ≤ startOff := by
            have hne : startOff ≠ 0 := fun h0 => hst_ne0 (by subst h0; rfl)
            omega
          cases hdrop4 : fastDropBytes (startOff - 4) atom.bytes with
          | nil => rw [hdrop4] at hok; cases hok
          | cons b0 r1 =>
            cases r1 with
            | nil => rw [hdrop4] at hok; cases hok
            | cons b1 r2 =>
              cases r2 with
              | nil => rw [hdrop4] at hok; cases hok
              | cons b2 r3 =>
                cases r3 with
                | nil => rw [hdrop4] at hok; cases hok
                | cons b3 tail0 =>
                  rw [hdrop4] at hok; dsimp only at hok
                  have hdrop4' : atom.bytes.drop (startOff - 4) = b0 :: b1 :: b2 :: b3 :: tail0 := by
                    rwa [← fastDropBytes_eq_drop]
                  have htail0 : tail0 = atom.bytes.drop startOff := by
                    have h := congrArg (List.drop 4) hdrop4'
                    rw [List.drop_drop, show startOff - 4 + 4 = startOff by omega] at h
                    exact h.symm
                  split at hok
                  · cases hok
                  · rename_i hns_n
                    have hns : noRelaxablePairAtFast atom.relocs (startOff - 4)
                        (fun () => (headWord4 [b0, b1, b2, b3], headWord4 tail0)) = true := by
                      cases h : noRelaxablePairAtFast atom.relocs (startOff - 4)
                          (fun () => (headWord4 [b0, b1, b2, b3], headWord4 tail0)) <;> simp_all
                    have hstart_none := noRelaxablePairAtFast_sound (atom := atom) (off := startOff - 4) (by
                      have hw0 : headWord4 [b0, b1, b2, b3] = Arm64.word32OfBytesLE atom.bytes (startOff - 4) := by
                        rw [headWord4_cons4 _ _ _ _ tail0, ← hdrop4', headWord4_drop]
                      have hw1 : headWord4 tail0 = Arm64.word32OfBytesLE atom.bytes (startOff - 4 + 4) := by
                        rw [htail0, headWord4_drop, show startOff - 4 + 4 = startOff by omega]
                      exact Prod.ext hw0 hw1) hns
                    have hno_start : (!decide (4 ≤ startOff) ||
                        ((relaxableAdrpAddAt atom (startOff - 4)).isNone &&
                         (relaxableGotPairAt atom (startOff - 4)).isNone &&
                         (relaxableTlsIePairAt atom (startOff - 4)).isNone)) = true := by
                      rcases hstart_none with ⟨ha, hg, ht⟩; simp [ha, hg, ht]
                    rcases checkSubBytesAndEnd_sound htail0 hok with ⟨⟨rest, happ⟩, hbytes_eq, hno_end⟩
                    have hdrop_len : (atom.bytes.drop (startOff - 4)).length = 4 + subAtom.bytes.length + rest.length := by
                      rw [hdrop4', happ]; simp; omega
                    have hsub_bnd : startOff + subAtom.bytes.length ≤ atom.bytes.length := by
                      rw [List.length_drop] at hdrop_len; omega
                    exact ⟨hal_par, hal_sub, hst4, hlen4, hsub_bnd, hbytes_eq,
                           hrel_all, htgt_all, hrel_agree, hno_start, hno_end⟩
/-! ## 2. `CodeAtomLoaded` & `Reaches` Enter/Exit Combinators -/
theorem codeAtomLoaded_subAtom {atom subAtom : CodeAtom} {pl : LinkPlacement} {startOff : Nat}
    (hok : checkSubCodeAtom atom subAtom startOff = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded subAtom (shiftAtomPl pl atom.id subAtom.id startOff) := by
  rcases checkSubCodeAtom_sound hok with
    ⟨hal_par, hal_sub, hst4, hlen4, hsub_bnd, hbytes_eq, hrel_all, htgt_all,
     hrel_agree, hno_strad, hno_end⟩
  unfold CodeAtomLoaded; apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hreal' := hreal; unfold codeAtomRealizesSlice at hreal'
  simp only [Bool.and_eq_true, beq_iff_eq] at hreal'
  rcases hreal' with ⟨⟨⟨⟨⟨hatom4, hsl_len⟩, hbase_al⟩, hbase_48_b⟩, _⟩, hwords⟩
  have hbase_48 : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 48 :=
    of_decide_eq_true hbase_48_b
  let len := subAtom.bytes.length
  let subSlice := (slice.drop startOff).take len
  let plSub := shiftAtomPl pl atom.id subAtom.id startOff
  have hsub_len : subSlice.length = len := by
    dsimp only [subSlice, len]; rw [List.length_take, List.length_drop, hsl_len]; omega
  have hst_toNat : (BitVec.ofNat 64 startOff).toNat = startOff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd_toNat : (pl.atomAddr atom.id + BitVec.ofNat 64 startOff).toNat =
      (pl.atomAddr atom.id).toNat + startOff := by
    rw [BitVec.toNat_add, hst_toNat, Nat.mod_eq_of_lt (by omega)]
  have hbase4 : (pl.atomAddr atom.id).toNat % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal_par)
      (Nat.dvd_of_mod_eq_zero hbase_al))
  have hsub_real : codeAtomRealizesSlice subAtom plSub subSlice = true := by
    unfold codeAtomRealizesSlice; dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self, hal_sub]
    have hmax4 : Nat.max 4 4 = 4 := rfl; rw [hmax4]
    have hmod4 : ((pl.atomAddr atom.id).toNat + startOff) % 4 = 0 := by omega
    have hb48 : (pl.atomAddr atom.id).toNat + startOff + len ≤ 2 ^ 48 := by omega
    have hdrop := drop_words_prefix (slice := slice) hno_strad
      (atom.bytes.length / 4) 0 (by decide) hst4 (by omega) (by omega)
      (by simpa using hwords)
    have h4len : 4 * (len / 4) = len := by omega
    have hwin' := take_words_window (subAtom := subAtom) (slice := slice) (startOff := startOff)
      hbytes_eq hrel_agree htgt_all hno_end
      (len / 4) (atom.bytes.length / 4 - startOff / 4) 0 (by omega) (by omega)
      (by simpa using hdrop)
    simp only [Nat.add_zero, h4len] at hwin'
    rw [← hbytes_eq] at hwin'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hlen4, hsub_len⟩, by rw [hadd_toNat]; exact hmod4⟩,
      by rw [hadd_toNat]; exact hb48⟩, hrel_all⟩, hwin'⟩
  have hcode_sub : codeAt (pl.atomAddr atom.id) slice ⊢
      codeAt (plSub.atomAddr subAtom.id) subSlice := by
    dsimp only [plSub, subSlice]; rw [shiftAtomPl_atomAddr_self]
    exact codeAt_subslice (by omega) (by omega)
  exact Entails.trans hcode_sub
    (Entails.trans (pure_sepConj_intro_left hsub_real Entails.rfl)
      (sepExists_intro
        (fun sl => ⌜codeAtomRealizesSlice subAtom plSub sl = true⌝ ∗
          codeAt (plSub.atomAddr subAtom.id) sl)
        subSlice))
/-- Lift a symbol `AbiCallOk` contract into a shifted `subAtom` context. -/
theorem liftSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat)
    {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_symAddr_apply]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h
/-- Lift an atom `AbiCallOk` contract into a shifted `subAtom` context (`hne` discharges `by decide`). -/
theorem liftAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat)
    {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit
      ((shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h
/-- Enter a pre-verified `subAtom` window of `spqrSendCoinsAtom` starting at `startOff` at local
offset `localOff`. -/
theorem reaches_with_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hok : checkSubCodeAtom spqrSendCoinsAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hk :
      let plSub := shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + offBv) (ctx ∗ rest) post := by
  subst hoff
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (hk (sepConj_elim_left _ _))
/-- Exit a `subAtom` window back to `pl.atomAddr spqrSendCoinsAtom.id + targetOff`. -/
theorem exit_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} {post : BitVec 64 → SepProp}
    {subAtom : CodeAtom} {startOff : Nat} {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hpc : pcSub = pl.atomAddr spqrSendCoinsAtom.id + targetOff := by
      try dsimp only []
      rw [shiftAtomPl_atomAddr_self]
      try simp only [BitVec.add_assoc]
      rfl)
    (hk : Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + targetOff) (ctx ∗ rest) post) :
    Reaches onExit pcSub
      ((CodeAtomLoaded subAtom (shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff) ∗ ctx) ∗
        rest) post := by
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest (sepConj_elim_right _ _)) hk
/-! ## 3. Pre-Verified `spqrSendCoinsAtom` Encoding Windows (`0x1004..0x2df4`) -/
@[expose] def encSub1004Atom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x1004 0x384
theorem encSub1004Atom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub1004Atom 0x1004 = true := by rfl_kernel

@[expose] def encSub1388Atom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x1388 0x534
theorem encSub1388Atom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub1388Atom 0x1388 = true := by rfl_kernel

@[expose] def encSub19c4Atom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x19c4 0x78
theorem encSub19c4Atom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub19c4Atom 0x19c4 = true := by rfl_kernel

@[expose] def encSub1e6cAtom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x1e6c 0x5c8
theorem encSub1e6cAtom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub1e6cAtom 0x1e6c = true := by rfl_kernel

@[expose] def encSub2434Atom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x2434 0x408
theorem encSub2434Atom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub2434Atom 0x2434 = true := by rfl_kernel

@[expose] def encSub283cAtom : CodeAtom := carveSubAtom spqrSendCoinsAtom "__spqr_send_enc_sub" 0x283c 0x5b8
theorem encSub283cAtom_ok : checkSubCodeAtom spqrSendCoinsAtom encSub283cAtom 0x283c = true := by rfl_kernel

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
