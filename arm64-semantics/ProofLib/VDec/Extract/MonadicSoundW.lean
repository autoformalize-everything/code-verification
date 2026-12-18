/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Monadic
public import ProofLib.VDec.Extract.StateSoundW

/-!
# World-Parametric Soundness of `VDec.Extract.Monadic` (`VDec.Extract.MonadicSoundW`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Defines the world-parametric effect-polymorphic weakest-precondition judgment
  `MProgOkW W` over `MProg` and proves once-and-for-all soundness of `evalMonadicOps` and
  `evalMonadicFuel` into `VDec.IR.wpOpsW W` and `VDec.IR.IRReachesW W` for any `W : VDecWorld`.
-/

public section

set_option autoImplicit false

namespace VDec.Extract

open AsmCore AtomSep VDec.IR

/-! ## Scoped Stack-`alloca` & `rwRegionsOwnW` Structural Lemmas -/

theorem rwRegionsOwnW_append (W : VDecWorld) (rw1 rw2 : List RWRegion) :
    rwRegionsOwnW W (rw1 ++ rw2) = W.sepConj (rwRegionsOwnW W rw1) (rwRegionsOwnW W rw2) := by
  induction rw1 with
  | nil => simp only [List.nil_append, rwRegionsOwnW, W.emp_sepConj]
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      simp only [List.cons_append, rwRegionsOwnW, ih, W.sepConj_assoc]

theorem rwRegionsOwnW_split_take_drop (W : VDecWorld) (rw : List RWRegion) (n : Nat) :
    rwRegionsOwnW W rw = W.sepConj (rwRegionsOwnW W (rw.take n)) (rwRegionsOwnW W (rw.drop n)) := by
  rw [← rwRegionsOwnW_append, List.take_append_drop]

theorem allocasUninitW_to_rwRegionsOwnW (W : VDecWorld) (ab : AllocaId → BitVec 64) :
    ∀ (allocas : List Nat) (idx : Nat),
      W.Entails (allocasUninitW W ab allocas idx)
        (rwRegionsOwnW W (allocasToRWRegions ab allocas idx))
  | [], _ => W.entails_refl
  | sz :: rest, idx =>
      W.sepConj_mono (ptsToUninit_to_rwBytesOwnW W (ab idx) sz)
        (allocasUninitW_to_rwRegionsOwnW W ab rest (idx + 1))

theorem AllocaRegionsMatchFrom_reclaimW {W : VDecWorld} {ab : AllocaId → BitVec 64} :
    ∀ {allocas : List Nat} {idx : Nat} {rw : List RWRegion},
      AllocaRegionsMatchFrom ab allocas idx rw →
      W.Entails (rwRegionsOwnW W rw)
        (W.bupd (W.sepConj (allocasUninitW W ab allocas idx)
          (rwRegionsOwnW W (rw.drop allocas.length))))
  | [], _, rw, _ => by
      simp only [allocasUninitW, List.length_nil, List.drop_zero, W.emp_sepConj]
      exact W.bupd_intro (rwRegionsOwnW W rw)
  | _ :: _, _, [], h => False.elim h
  | sz :: rest, idx, (base, obs) :: rwRest, ⟨hbase, hlen, hrest⟩ => by
      subst hbase
      simp only [rwRegionsOwnW, allocasUninitW, List.length_cons, List.drop_succ_cons]
      have h1 : W.Entails (rwBytesOwnW W (ab idx) obs) (W.bupd (W.ptsToUninit (ab idx) sz)) := by
        rw [← hlen]; exact rwBytesOwnW_to_ptsToUninit W (ab idx) obs
      have h2 := AllocaRegionsMatchFrom_reclaimW (W := W) hrest
      refine W.entails_trans (W.sepConj_mono h1 h2) ?_
      refine W.entails_trans (W.bupd_sepConj _ _) ?_
      exact W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)

theorem AllocaRegionsMatch_reclaimW {W : VDecWorld} {ab : AllocaId → BitVec 64}
    {allocas : List Nat} {rw : List RWRegion} (hm : AllocaRegionsMatch ab allocas rw) :
    W.Entails (rwRegionsOwnW W rw)
      (W.bupd (W.sepConj (allocasUninitW W ab allocas 0)
        (rwRegionsOwnW W (rw.drop allocas.length)))) :=
  AllocaRegionsMatchFrom_reclaimW hm

theorem rwRegionsOwnW_to_allocasUninitW {W : VDecWorld} {ab : AllocaId → BitVec 64}
    {allocas : List Nat} {idx : Nat} {rwPrefix : List RWRegion}
    (hlen : rwPrefix.length = allocas.length)
    (hm : AllocaRegionsMatchFrom ab allocas idx rwPrefix) :
    W.Entails (rwRegionsOwnW W rwPrefix) (W.bupd (allocasUninitW W ab allocas idx)) := by
  have h := AllocaRegionsMatchFrom_reclaimW (W := W) hm
  have hdrop : rwPrefix.drop allocas.length = [] := by
    rw [← hlen, List.drop_length]
  rw [hdrop, rwRegionsOwnW, W.sepConj_emp] at h
  exact h

/-! ## Contiguous 16-Byte Read & Length Helpers -/

private theorem encodeStoreVal_lengthW (w : MemWidth) (v : Val) :
    (encodeStoreVal w v).length = w.bytes := by
  cases w <;> rfl

private theorem leBytes64_lengthW (v : BitVec 64) : (AsmCore.leBytes64 v).length = 8 := rfl

private theorem leBytes128_lengthW (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := rfl

private theorem val_as64_truncate32W (v : Val) : v.as64.truncate 32 = v.as32 := by
  cases v with
  | i64 _ => rfl
  | i32 x =>
      simp only [Val.as64, Val.as32]
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 32 (BitVec.setWidth 64 x)).toNat = x.toNat
      simp only [BitVec.toNat_setWidth]
      omega
  | v128 _ => rfl
  | flags _ => rfl

private theorem encodeAtomicRmwBytes_i64_as64W (op : AtomicRmwOp) (w : MemWidth)
    (oldBs : List (BitVec 8)) (v : Val) :
    encodeAtomicRmwBytes op w oldBs (.i64 v.as64) = encodeAtomicRmwBytes op w oldBs v := rfl

private theorem encodeCasBytes_i64_as64W (w : MemWidth) (oldBs : List (BitVec 8))
    (cmp newVal : Val) :
    encodeCasBytes w oldBs (.i64 cmp.as64) (.i64 newVal.as64) =
      encodeCasBytes w oldBs cmp newVal := by
  cases w
  · simp only [encodeCasBytes, casExpectedVal, encodeStoreVal, Val.as32, val_as64_truncate32W]
  · simp only [encodeCasBytes, casExpectedVal, encodeStoreVal, Val.as32, val_as64_truncate32W]
  · simp only [encodeCasBytes, casExpectedVal, encodeStoreVal, Val.as32, val_as64_truncate32W]
  · rfl

private theorem encodeAtomicRmwBytes_lengthW (op : AtomicRmwOp) (w : MemWidth)
    (oldBs : List (BitVec 8)) (arg : Val) :
    (encodeAtomicRmwBytes op w oldBs arg).length = w.bytes :=
  encodeStoreVal_lengthW w _

private theorem encodeCasBytes_lengthW {w : MemWidth} {oldBs : List (BitVec 8)}
    (h : oldBs.length = w.bytes) (cmp newVal : Val) :
    (encodeCasBytes w oldBs cmp newVal).length = w.bytes := by
  unfold encodeCasBytes
  split
  · exact encodeStoreVal_lengthW w newVal
  · exact h

/-- Contiguous 16-byte focusing corollary of `readStateMem16_soundW` (used for `.loadQ`). -/
theorem readStateMem16_soundW_contiguous {W : VDecWorld} {ro : List SepRegion}
    {rw : List RWRegion} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hread : readStateMem16 (sepRegionsToMem ro) rw addr = some bs) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      bs.length = 16 ∧
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro))
        (W.sepConj (W.ptsTo addr dq bs) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr dq bs) R)
        (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro)) := by
  obtain ⟨dq, R, hlen1, hlen2, hsplit, hunsplit⟩ := readStateMem16_soundW (W := W) hread
  have hlen : bs.length = 16 := by
    have htd : bs.take 8 ++ bs.drop 8 = bs := List.take_append_drop 8 bs
    have hsum : (bs.take 8).length + (bs.drop 8).length = bs.length := by
      rw [← List.length_append, htd]
    omega
  have happ : W.ptsTo addr dq bs =
      W.sepConj (W.ptsTo addr dq (bs.take 8)) (W.ptsTo (addr + 8#64) dq (bs.drop 8)) := by
    have htd : bs.take 8 ++ bs.drop 8 = bs := List.take_append_drop 8 bs
    have h64 : (bs.take 8).length + (bs.drop 8).length ≤ 2 ^ 64 := by omega
    have h := W.ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take 8) (bs2 := bs.drop 8) h64
    rw [htd, hlen1] at h
    exact h
  refine ⟨dq, R, hlen, ?_, ?_⟩
  · rw [happ, W.sepConj_assoc]; exact hsplit
  · rw [happ, W.sepConj_assoc]; exact hunsplit

/-! ## Inductive Weakest-Precondition Judgment `MProgOkW` -/

/-- Precondition shape at a tail call over `W : VDecWorld`. -/
@[expose, reducible] def tailPreWithW (W : VDecWorld) (pre R : W.Prop_) :
    Option W.Prop_ → W.Prop_
  | none => W.sepConj pre R
  | some reclaim => W.sepConj pre (W.sepConj reclaim R)

/-- Stack-alloca tail-reclaim resource for `allocas` placed at `ab` over `W : VDecWorld`. -/
@[expose, reducible] def allocaTailReclaimW (W : VDecWorld) (ab : AllocaId → BitVec 64)
    (allocas : List Nat) : Option W.Prop_ :=
  match allocas with
  | [] => none
  | _ :: _ => some (allocasUninitW W ab allocas 0)

/-- Expected tail-call postcondition for a function with stack `allocas` over `W : VDecWorld`. -/
@[expose, reducible] def allocaTailPostW (W : VDecWorld) (ab : AllocaId → BitVec 64)
    (allocas : List Nat) (post : List Val → W.Prop_) : List Val → W.Prop_ :=
  match allocas with
  | [] => fun rv => W.sepConj (post rv) (allocasUninitW W ab [] 0)
  | _ :: _ => post

/-- Core effect-polymorphic weakest-precondition judgment for `MProg` over `W : VDecWorld`. -/
inductive MProgOkCoreW (W : VDecWorld) (callees : CalleeEnvW W) (ro : List SepRegion)
    (tailPost : List Val → W.Prop_) (tailReclaim : Option W.Prop_) :
    {α : Type} → MProg α → List RWRegion → W.Prop_ → (α → List RWRegion → W.Prop_) → Prop where
  | ret {α : Type} {a : α} {rw : List RWRegion} {P : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} :
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (Q a rw)) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.ret a) rw P Q
  | undef64 {α : Type} {k : BitVec 64 → MProg α}
      {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} :
      (∀ v : BitVec 64, MProgOkCoreW W callees ro tailPost tailReclaim (k v) rw P Q) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.undef64 k) rw P Q
  | readMem {α : Type} {addr : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {bs : List (BitVec 8)} :
      readStateMem (sepRegionsToMem ro) rw addr w = some bs →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readMem addr w k) rw P Q
  | readMemPtsTo {α : Type} {addr : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {dq : Dfrac} {bs : List (BitVec 8)} :
      bs.length = w.bytes →
      W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readMem addr w k) rw P Q
  | readMem16 {α : Type} {addr : BitVec 64} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {bs : List (BitVec 8)} :
      readStateMem16 (sepRegionsToMem ro) rw addr = some bs →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readMem16 addr k) rw P Q
  | readMem16PtsTo {α : Type} {addr : BitVec 64} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {dq : Dfrac} {bs : List (BitVec 8)} :
      bs.length = 16 →
      W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readMem16 addr k) rw P Q
  | readMem32 {α : Type} {addr : BitVec 64} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {bs : List (BitVec 8)} :
      readStateMem32 (sepRegionsToMem ro) rw addr = some bs →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readMem32 addr k) rw P Q
  | readMem32PtsTo {α : Type} {addr : BitVec 64} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {dq : Dfrac} {bs : List (BitVec 8)} :
      bs.length = 32 →
      W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readMem32 addr k) rw P Q
  | readMemN {α : Type} {addr : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {bs : List (BitVec 8)} :
      readStateMemN (sepRegionsToMem ro) rw addr len = some bs →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readMemN addr len k) rw P Q
  | readMemNPtsTo {α : Type} {addr : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {dq : Dfrac} {bs : List (BitVec 8)} :
      bs.length = len →
      W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readMemN addr len k) rw P Q
  | writeMem {α : Type} {addr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
      {rw rw' : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_} :
      writeRWRegions rw addr patch = some rw' →
      MProgOkCoreW W callees ro tailPost tailReclaim k rw' P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.writeMem addr patch k) rw P Q
  | readAtomic {α : Type} {addr : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
      {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {bs : List (BitVec 8)} :
      w.isAligned addr = true →
      readStateMem (sepRegionsToMem ro) rw addr w = some bs →
      MProgOkCoreW W callees ro tailPost tailReclaim (k bs) rw P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.readAtomic addr w k) rw P Q
  | writeAtomic {α : Type} {addr : BitVec 64} {w : MemWidth} {patch : List (BitVec 8)}
      {k : MProg α} {rw rw' : List RWRegion} {P : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} :
      w.isAligned addr = true →
      patch.length = w.bytes →
      writeRWRegions rw addr patch = some rw' →
      MProgOkCoreW W callees ro tailPost tailReclaim k rw' P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.writeAtomic addr w patch k) rw P Q
  | atomicRmwOp {α : Type} {op : AtomicRmwOp} {w : MemWidth} {addr val : BitVec 64}
      {k : List (BitVec 8) → MProg α} {rw rw' : List RWRegion} {P : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} {oldBs : List (BitVec 8)} :
      w.isAligned addr = true →
      readRWRegions rw addr w = .hit oldBs →
      writeRWRegions rw addr (encodeAtomicRmwBytes op w oldBs (.i64 val)) = some rw' →
      MProgOkCoreW W callees ro tailPost tailReclaim (k oldBs) rw' P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.atomicRmwOp op w addr val k) rw P Q
  | casOp {α : Type} {w : MemWidth} {addr cmp newVal : BitVec 64}
      {k : List (BitVec 8) → MProg α} {rw rw' : List RWRegion} {P : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} {oldBs : List (BitVec 8)} :
      w.isAligned addr = true →
      readRWRegions rw addr w = .hit oldBs →
      writeRWRegions rw addr (encodeCasBytes w oldBs (.i64 cmp) (.i64 newVal)) = some rw' →
      MProgOkCoreW W callees ro tailPost tailReclaim (k oldBs) rw' P Q →
      MProgOkCoreW W callees ro tailPost tailReclaim (.casOp w addr cmp newVal k) rw P Q
  | stxrOp {α : Type} {w : MemWidth} {addr : BitVec 64} {patch : List (BitVec 8)}
      {k : BitVec 32 → MProg α} {rw rw' : List RWRegion} {P R : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} {fuel : Nat} {oldBs : List (BitVec 8)} :
      w.isAligned addr = true →
      patch.length = w.bytes →
      readRWRegions rw addr w = .hit oldBs →
      writeRWRegions rw addr patch = some rw' →
      W.Entails P (W.sepConj (W.exclFuel fuel) R) →
      MProgOkCoreW W callees ro tailPost tailReclaim (k 0#32) rw'
        (W.sepConj (W.exclFuel fuel) R) Q →
      (0 < fuel → MProgOkCoreW W callees ro tailPost tailReclaim (k 1#32) rw
        (W.sepConj (W.exclFuel (fuel - 1)) R) Q) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.stxrOp w addr patch k) rw P Q
  | call {α : Type} {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
      {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {spec : IRCallSpecW W} {R : W.Prop_}
      {rwOf : List Val → List RWRegion} {pOf : List Val → W.Prop_} :
      callees.hasCall sym spec →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (W.sepConj (spec.pre args) R)) →
      (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
        W.Entails (W.sepConj (spec.post args rv) R)
          (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf rv))
            (W.sepConj (regionsOwnW W ro) (pOf rv))))) →
      (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
        MProgOkCoreW W callees ro tailPost tailReclaim (k rv) (rwOf rv) (pOf rv) Q) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.call sym args rc k) rw P Q
  | callIndirect {α : Type} {target : BitVec 64} {args : List Val} {rc : Nat}
      {k : List Val → MProg α} {rw : List RWRegion} {P : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} {spec : IRCallSpecW W} {R : W.Prop_}
      {rwOf : List Val → List RWRegion} {pOf : List Val → W.Prop_} :
      callees.hasCallAddr target spec →
      spec.isSret = false →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (W.sepConj (spec.pre args) R)) →
      (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
        W.Entails (W.sepConj (spec.post args rv) R)
          (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf rv))
            (W.sepConj (regionsOwnW W ro) (pOf rv))))) →
      (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
        MProgOkCoreW W callees ro tailPost tailReclaim (k rv) (rwOf rv) (pOf rv) Q) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.callIndirect target args rc k) rw P Q
  | callIndirectSret {α : Type} {target : BitVec 64} {args : List Val} {rc : Nat}
      {k : List Val → MProg α} {rw : List RWRegion} {P : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} {spec : IRCallSpecW W} {R : W.Prop_}
      {rwOf : List Val → List RWRegion} {pOf : List Val → W.Prop_} :
      callees.hasCallAddr target spec →
      spec.isSret = true →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (W.sepConj (spec.pre args) R)) →
      (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
        W.Entails (W.sepConj (spec.post args rv) R)
          (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf rv))
            (W.sepConj (regionsOwnW W ro) (pOf rv))))) →
      (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
        MProgOkCoreW W callees ro tailPost tailReclaim (k rv) (rwOf rv) (pOf rv) Q) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.callIndirectSret target args rc k) rw P Q
  | tailCall {α : Type} {sym : SymId} {args : List Val} {rw : List RWRegion}
      {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {spec : IRCallSpecW W} {R : W.Prop_} :
      callees.hasCall sym spec →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (tailPreWithW W (spec.pre args) R tailReclaim)) →
      (∀ rv : List Val, W.Entails (W.sepConj (spec.post args rv) R) (W.bupd (tailPost rv))) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.tailCall sym args) rw P Q
  | tailCallIndirect {α : Type} {target : BitVec 64} {args : List Val} {rw : List RWRegion}
      {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {spec : IRCallSpecW W} {R : W.Prop_} :
      callees.hasCallAddr target spec →
      spec.isSret = false →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (tailPreWithW W (spec.pre args) R tailReclaim)) →
      (∀ rv : List Val, W.Entails (W.sepConj (spec.post args rv) R) (W.bupd (tailPost rv))) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.tailCallIndirect target args) rw P Q
  | callNoRet {α : Type} {sym : SymId} {args : List Val} {rw : List RWRegion}
      {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
      {spec : IRCallSpecW W} {R : W.Prop_} :
      callees.hasCall sym spec →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (W.sepConj (spec.pre args) R)) →
      (∀ rv : List Val, W.Entails (spec.post args rv) (W.pure False)) →
      MProgOkCoreW W callees ro tailPost tailReclaim (.callNoRet sym args) rw P Q
  | bupd {α : Type} {p : MProg α} {rw rw' : List RWRegion} {P P' : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} :
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P'))) →
      MProgOkCoreW W callees ro tailPost tailReclaim p rw' P' Q →
      MProgOkCoreW W callees ro tailPost tailReclaim p rw P Q
  | pure_left {α : Type} {p : MProg α} {rw : List RWRegion} {φ : Prop} {P : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} :
      (φ → MProgOkCoreW W callees ro tailPost tailReclaim p rw P Q) →
      MProgOkCoreW W callees ro tailPost tailReclaim p rw (W.sepConj (W.pure φ) P) Q
  | exists_left {α β : Type} {p : MProg α} {rw : List RWRegion} {Φ : β → W.Prop_}
      {Q : α → List RWRegion → W.Prop_} :
      (∀ x : β, MProgOkCoreW W callees ro tailPost tailReclaim p rw (Φ x) Q) →
      MProgOkCoreW W callees ro tailPost tailReclaim p rw (W.sepExists Φ) Q
  | materialize_uninit {α : Type} {p : MProg α} {rw : List RWRegion} {R : W.Prop_}
      {Q : α → List RWRegion → W.Prop_} (addr : BitVec 64) (len : Nat) :
      (∀ bs : List (BitVec 8), bs.length = len →
        MProgOkCoreW W callees ro tailPost tailReclaim p rw
          (W.sepConj (W.ptsTo addr .full bs) R) Q) →
      MProgOkCoreW W callees ro tailPost tailReclaim p rw
        (W.sepConj (W.ptsToUninit addr len) R) Q

/-- Effect-polymorphic weakest-precondition judgment for `MProg` over `W : VDecWorld`. -/
abbrev MProgOkW (W : VDecWorld) (callees : CalleeEnvW W) (ro : List SepRegion)
    (tailPost : List Val → W.Prop_) {α : Type} (p : MProg α)
    (rw : List RWRegion) (P : W.Prop_) (Q : α → List RWRegion → W.Prop_)
    (tailReclaim : Option W.Prop_ := none) : Prop :=
  MProgOkCoreW W callees ro tailPost tailReclaim p rw P Q

/-! ## Inversion Helpers for `MProgOkW` into `wpOpsW` -/

private def MProgOkStepW (W : VDecWorld) (callees : CalleeEnvW W) (ro : List SepRegion)
    (tailPost : List Val → W.Prop_) (tailReclaim : Option W.Prop_) {α : Type} :
    MProg α → List RWRegion → W.Prop_ → (α → List RWRegion → W.Prop_) → Prop
  | .ret a, rw, P, Q =>
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (Q a rw))
  | .fail, _, _, _ => False
  | .undef64 k, rw, P, Q =>
      ∀ v : BitVec 64, MProgOkW W callees ro tailPost (k v) rw P Q tailReclaim
  | .readMem addr w k, rw, P, Q =>
      (∃ bs, readStateMem (sepRegionsToMem ro) rw addr w = some bs ∧
        MProgOkW W callees ro tailPost (k bs) rw P Q tailReclaim) ∨
      (∃ dq bs R, bs.length = w.bytes ∧ W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        MProgOkW W callees ro tailPost (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q tailReclaim)
  | .readMem16 addr k, rw, P, Q =>
      (∃ bs, readStateMem16 (sepRegionsToMem ro) rw addr = some bs ∧
        MProgOkW W callees ro tailPost (k bs) rw P Q tailReclaim) ∨
      (∃ dq bs R, bs.length = 16 ∧ W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        MProgOkW W callees ro tailPost (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q tailReclaim)
  | .readMem32 addr k, rw, P, Q =>
      (∃ bs, readStateMem32 (sepRegionsToMem ro) rw addr = some bs ∧
        MProgOkW W callees ro tailPost (k bs) rw P Q tailReclaim) ∨
      (∃ dq bs R, bs.length = 32 ∧ W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        MProgOkW W callees ro tailPost (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q tailReclaim)
  | .readMemN addr len k, rw, P, Q =>
      (∃ bs, readStateMemN (sepRegionsToMem ro) rw addr len = some bs ∧
        MProgOkW W callees ro tailPost (k bs) rw P Q tailReclaim) ∨
      (∃ dq bs R, bs.length = len ∧ W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        MProgOkW W callees ro tailPost (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q tailReclaim)
  | .writeMem addr patch k, rw, P, Q =>
      ∃ rw', writeRWRegions rw addr patch = some rw' ∧
        MProgOkW W callees ro tailPost k rw' P Q tailReclaim
  | .readAtomic addr w k, rw, P, Q =>
      ∃ bs, w.isAligned addr = true ∧
        readStateMem (sepRegionsToMem ro) rw addr w = some bs ∧
        MProgOkW W callees ro tailPost (k bs) rw P Q tailReclaim
  | .writeAtomic addr w patch k, rw, P, Q =>
      ∃ rw', w.isAligned addr = true ∧ patch.length = w.bytes ∧
        writeRWRegions rw addr patch = some rw' ∧
        MProgOkW W callees ro tailPost k rw' P Q tailReclaim
  | .atomicRmwOp op w addr val k, rw, P, Q =>
      ∃ oldBs rw', w.isAligned addr = true ∧
        readRWRegions rw addr w = .hit oldBs ∧
        writeRWRegions rw addr (encodeAtomicRmwBytes op w oldBs (.i64 val)) = some rw' ∧
        MProgOkW W callees ro tailPost (k oldBs) rw' P Q tailReclaim
  | .casOp w addr cmp newVal k, rw, P, Q =>
      ∃ oldBs rw', w.isAligned addr = true ∧
        readRWRegions rw addr w = .hit oldBs ∧
        writeRWRegions rw addr (encodeCasBytes w oldBs (.i64 cmp) (.i64 newVal)) = some rw' ∧
        MProgOkW W callees ro tailPost (k oldBs) rw' P Q tailReclaim
  | .stxrOp w addr patch k, rw, P, Q =>
      ∃ fuel oldBs rw' R, w.isAligned addr = true ∧ patch.length = w.bytes ∧
        readRWRegions rw addr w = .hit oldBs ∧
        writeRWRegions rw addr patch = some rw' ∧
        W.Entails P (W.sepConj (W.exclFuel fuel) R) ∧
        MProgOkW W callees ro tailPost (k 0#32) rw' (W.sepConj (W.exclFuel fuel) R) Q tailReclaim ∧
        (0 < fuel → MProgOkW W callees ro tailPost (k 1#32) rw
          (W.sepConj (W.exclFuel (fuel - 1)) R) Q tailReclaim)
  | .call sym args rc k, rw, P, Q =>
      ∃ (spec : IRCallSpecW W) (R : W.Prop_) (rwOf : List Val → List RWRegion)
        (pOf : List Val → W.Prop_),
        callees.hasCall sym spec ∧
        W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
          (W.bupd (W.sepConj (spec.pre args) R)) ∧
        (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
          W.Entails (W.sepConj (spec.post args rv) R)
            (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf rv))
              (W.sepConj (regionsOwnW W ro) (pOf rv))))) ∧
        (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
          MProgOkW W callees ro tailPost (k rv) (rwOf rv) (pOf rv) Q tailReclaim)
  | .callIndirect target args rc k, rw, P, Q =>
      ∃ (spec : IRCallSpecW W) (R : W.Prop_) (rwOf : List Val → List RWRegion)
        (pOf : List Val → W.Prop_),
        callees.hasCallAddr target spec ∧
        spec.isSret = false ∧
        W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
          (W.bupd (W.sepConj (spec.pre args) R)) ∧
        (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
          W.Entails (W.sepConj (spec.post args rv) R)
            (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf rv))
              (W.sepConj (regionsOwnW W ro) (pOf rv))))) ∧
        (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
          MProgOkW W callees ro tailPost (k rv) (rwOf rv) (pOf rv) Q tailReclaim)
  | .callIndirectSret target args rc k, rw, P, Q =>
      ∃ (spec : IRCallSpecW W) (R : W.Prop_) (rwOf : List Val → List RWRegion)
        (pOf : List Val → W.Prop_),
        callees.hasCallAddr target spec ∧
        spec.isSret = true ∧
        W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
          (W.bupd (W.sepConj (spec.pre args) R)) ∧
        (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
          W.Entails (W.sepConj (spec.post args rv) R)
            (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf rv))
              (W.sepConj (regionsOwnW W ro) (pOf rv))))) ∧
        (∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
          MProgOkW W callees ro tailPost (k rv) (rwOf rv) (pOf rv) Q tailReclaim)
  | .tailCall sym args, rw, P, _ =>
      ∃ spec R, callees.hasCall sym spec ∧
        W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
          (W.bupd (tailPreWithW W (spec.pre args) R tailReclaim)) ∧
        (∀ rv : List Val, W.Entails (W.sepConj (spec.post args rv) R) (W.bupd (tailPost rv)))
  | .tailCallIndirect target args, rw, P, _ =>
      ∃ spec R, callees.hasCallAddr target spec ∧
        spec.isSret = false ∧
        W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
          (W.bupd (tailPreWithW W (spec.pre args) R tailReclaim)) ∧
        (∀ rv : List Val, W.Entails (W.sepConj (spec.post args rv) R) (W.bupd (tailPost rv)))
  | .callNoRet sym args, rw, P, _ =>
      ∃ spec R, callees.hasCall sym spec ∧
        W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
          (W.bupd (W.sepConj (spec.pre args) R)) ∧
        (∀ rv : List Val, W.Entails (spec.post args rv) (W.pure False))

variable [FpSemantics]

private theorem mprogOkW_lift_wpOpsW {W : VDecWorld}
    {callees : CalleeEnvW W} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_}
    {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    {ops : List Op} {env : List Val} {kWp : List Val → W.Prop_ → Prop}
    (hok : MProgOkW W callees ro tailPost p rw P Q tailReclaim)
    (hstep : ∀ rw' P',
      MProgOkStepW W callees ro tailPost tailReclaim p rw' P' Q →
      wpOpsW W callees ab ops env
        (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P')) kWp) :
    wpOpsW W callees ab ops env
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) kWp := by
  induction hok with
  | ret h => exact hstep _ _ h
  | undef64 hk => exact hstep _ _ hk
  | readMem hr hk => exact hstep _ _ (Or.inl ⟨_, hr, hk⟩)
  | readMemPtsTo hlen hpre hk => exact hstep _ _ (Or.inr ⟨_, _, _, hlen, hpre, hk⟩)
  | readMem16 hr hk => exact hstep _ _ (Or.inl ⟨_, hr, hk⟩)
  | readMem16PtsTo hlen hpre hk => exact hstep _ _ (Or.inr ⟨_, _, _, hlen, hpre, hk⟩)
  | readMem32 hr hk => exact hstep _ _ (Or.inl ⟨_, hr, hk⟩)
  | readMem32PtsTo hlen hpre hk => exact hstep _ _ (Or.inr ⟨_, _, _, hlen, hpre, hk⟩)
  | readMemN hr hk => exact hstep _ _ (Or.inl ⟨_, hr, hk⟩)
  | readMemNPtsTo hlen hpre hk => exact hstep _ _ (Or.inr ⟨_, _, _, hlen, hpre, hk⟩)
  | writeMem hw hk => exact hstep _ _ ⟨_, hw, hk⟩
  | readAtomic hal hr hk => exact hstep _ _ ⟨_, hal, hr, hk⟩
  | writeAtomic hal hlen hw hk => exact hstep _ _ ⟨_, hal, hlen, hw, hk⟩
  | atomicRmwOp hal hr hw hk => exact hstep _ _ ⟨_, _, hal, hr, hw, hk⟩
  | casOp hal hr hw hk => exact hstep _ _ ⟨_, _, hal, hr, hw, hk⟩
  | stxrOp hal hlen hr hw hfuel hkS hkF =>
      exact hstep _ _ ⟨_, _, _, _, hal, hlen, hr, hw, hfuel, hkS, hkF⟩
  | call hc hp hpost hn => exact hstep _ _ ⟨_, _, _, _, hc, hp, hpost, hn⟩
  | callIndirect hc hsret hp hpost hn => exact hstep _ _ ⟨_, _, _, _, hc, hsret, hp, hpost, hn⟩
  | callIndirectSret hc hsret hp hpost hn => exact hstep _ _ ⟨_, _, _, _, hc, hsret, hp, hpost, hn⟩
  | tailCall hc hp hr => exact hstep _ _ ⟨_, _, hc, hp, hr⟩
  | tailCallIndirect hc hsret hp hr => exact hstep _ _ ⟨_, _, hc, hsret, hp, hr⟩
  | callNoRet hc hp hf => exact hstep _ _ ⟨_, _, hc, hp, hf⟩
  | bupd hupd _ ih => exact wpOpsW_bupd hupd (ih hstep)
  | pure_left _ ih =>
      rw [← W.sepConj_assoc, W.sepConj_comm (W.sepConj (rwRegionsOwnW W _) (regionsOwnW W ro)),
          W.sepConj_assoc]
      exact wpOpsW.pure_left fun hφ =>
        wpOpsW.conseq
          (W.entails_of_eq (by rw [W.sepConj_comm, W.sepConj_assoc])) (ih hφ hstep)
  | exists_left _ ih =>
      rw [← W.sepConj_assoc, W.sepExists_sepConj_r]
      exact wpOpsW.exists_left fun x =>
        wpOpsW.conseq (W.entails_of_eq (W.sepConj_assoc _ _ _)) (ih x hstep)
  | materialize_uninit addr len _ ih =>
      refine wpOpsW_materialize_uninit_pre addr len
        (W.entails_of_eq (by
          rw [W.sepConj_left_comm (regionsOwnW W ro) (W.ptsToUninit addr len),
              W.sepConj_left_comm (rwRegionsOwnW W _) (W.ptsToUninit addr len)]))
        fun bs hbs => ?_
      exact wpOpsW.conseq
        (W.entails_of_eq (by
          rw [W.sepConj_left_comm (W.ptsTo addr .full bs) (rwRegionsOwnW W _),
              W.sepConj_left_comm (W.ptsTo addr .full bs) (regionsOwnW W ro)]))
        (ih bs hbs hstep)

/-! ## Once-and-for-All Soundness of `evalMonadicOps` and `evalMonadicFuel` over `W : VDecWorld` -/

theorem evalMonadicOps_soundW {W : VDecWorld}
    {callees : CalleeEnvW W} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_}
    {tailReclaim : Option W.Prop_}
    {α : Type} {ops : List Op} {env : List Val}
    {k : List Val → MProg α} {rw : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    {kWp : List Val → W.Prop_ → Prop}
    (hok : MProgOkW W callees ro tailPost
      ((evalMonadicOps callees.symAddr ab ops env).bind k) rw P Q tailReclaim)
    (hcont : ∀ env' rw' P',
      MProgOkW W callees ro tailPost (k env') rw' P' Q tailReclaim →
      wpOpsW W callees ab [] env'
        (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) P')) kWp) :
    wpOpsW W callees ab ops env
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) kWp := by
  induction ops generalizing env rw P with
  | nil => exact hcont env rw P hok
  | cons op rest ih =>
      cases op with
      | pure pop argIdxs =>
          exact wpOpsW_step (ih hok)
      | undef64 =>
          simp only [evalMonadicOps, MProg.undef64_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw' P' hnext => ?_
          exact wpOpsW_step (fun v => ih (hnext v))
      | load w signed out64 addrIdx =>
          simp only [evalMonadicOps, MProg.readMem_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw' P' hstep => ?_
          rcases hstep with ⟨bs, hr, hnext⟩ | ⟨dq, bs, R, hlen, hpre, hnext⟩
          · obtain ⟨dq, Rmem, hlen, hsplit, hunsplit⟩ := readStateMem_soundW (W := W) hr
            refine wpOpsW_step ⟨dq, bs, W.sepConj Rmem P', hlen, ?_, ?_⟩
            · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hunsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
          · refine wpOpsW_step ⟨dq, bs,
              W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R), hlen, ?_, ?_⟩
            · exact W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpre))
                (W.entails_of_eq (by
                  rw [W.sepConj_left_comm (regionsOwnW W ro) (W.ptsTo _ dq bs),
                      W.sepConj_left_comm (rwRegionsOwnW W rw') (W.ptsTo _ dq bs)]))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_of_eq (by
                rw [W.sepConj_left_comm (W.ptsTo _ dq bs) (rwRegionsOwnW W rw'),
                    W.sepConj_left_comm (W.ptsTo _ dq bs) (regionsOwnW W ro)])
      | loadPair64 addrIdx =>
          simp only [evalMonadicOps, MProg.readMem16_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw' P' hstep => ?_
          rcases hstep with ⟨bs, hr, hnext⟩ | ⟨dq, bs, R, hlen, hpre, hnext⟩
          · obtain ⟨dq, Rmem, hlen1, hlen2, hsplit, hunsplit⟩ := readStateMem16_soundW (W := W) hr
            refine wpOpsW_step ⟨dq, bs.take 8, bs.drop 8, W.sepConj Rmem P', hlen1, hlen2, ?_, ?_⟩
            · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hsplit)
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_trans
                (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
                (W.entails_trans (W.sepConj_mono_left P' hunsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
          · have hlen1 : (bs.take 8).length = 8 := by simp [hlen]
            have hlen2 : (bs.drop 8).length = 8 := by simp [hlen]
            have hjoin : W.ptsTo (envGet env addrIdx).as64 dq bs =
                W.sepConj (W.ptsTo (envGet env addrIdx).as64 dq (bs.take 8))
                  (W.ptsTo ((envGet env addrIdx).as64 + 8#64) dq (bs.drop 8)) := by
              have h := W.ptsTo_append (addr := (envGet env addrIdx).as64) (dq := dq)
                (bs1 := bs.take 8) (bs2 := bs.drop 8) (by simp [hlen1, hlen2])
              simpa [List.take_append_drop, hlen1] using h
            refine wpOpsW_step ⟨dq, bs.take 8, bs.drop 8,
              W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R), hlen1, hlen2, ?_, ?_⟩
            · exact W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpre))
                (W.entails_of_eq (by
                  rw [W.sepConj_left_comm (regionsOwnW W ro) (W.ptsTo _ dq bs),
                      W.sepConj_left_comm (rwRegionsOwnW W rw') (W.ptsTo _ dq bs),
                      hjoin, W.sepConj_assoc]))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_of_eq (by
                rw [← W.sepConj_assoc, ← hjoin,
                    W.sepConj_left_comm (W.ptsTo _ dq bs) (rwRegionsOwnW W rw'),
                    W.sepConj_left_comm (W.ptsTo _ dq bs) (regionsOwnW W ro)])
      | loadD addrIdx =>
          simp only [evalMonadicOps, MProg.readMem_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw' P' hstep => ?_
          rcases hstep with ⟨bs, hr, hnext⟩ | ⟨dq, bs, R, hlen, hpre, hnext⟩
          · obtain ⟨dq, Rmem, hlen, hsplit, hunsplit⟩ := readStateMem_soundW (W := W) hr
            refine wpOpsW_step ⟨dq, bs, W.sepConj Rmem P', hlen, ?_, ?_⟩
            · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hunsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
          · refine wpOpsW_step ⟨dq, bs,
              W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R), hlen, ?_, ?_⟩
            · exact W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpre))
                (W.entails_of_eq (by
                  rw [W.sepConj_left_comm (regionsOwnW W ro) (W.ptsTo _ dq bs),
                      W.sepConj_left_comm (rwRegionsOwnW W rw') (W.ptsTo _ dq bs)]))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_of_eq (by
                rw [W.sepConj_left_comm (W.ptsTo _ dq bs) (rwRegionsOwnW W rw'),
                    W.sepConj_left_comm (W.ptsTo _ dq bs) (regionsOwnW W ro)])
      | loadQ addrIdx =>
          simp only [evalMonadicOps, MProg.readMem16_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw' P' hstep => ?_
          rcases hstep with ⟨bs, hr, hnext⟩ | ⟨dq, bs, R, hlen, hpre, hnext⟩
          · obtain ⟨dq, Rmem, hlen, hsplit, hunsplit⟩ := readStateMem16_soundW_contiguous (W := W) hr
            refine wpOpsW_step ⟨dq, bs, W.sepConj Rmem P', hlen, ?_, ?_⟩
            · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hunsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
          · refine wpOpsW_step ⟨dq, bs,
              W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R), hlen, ?_, ?_⟩
            · exact W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpre))
                (W.entails_of_eq (by
                  rw [W.sepConj_left_comm (regionsOwnW W ro) (W.ptsTo _ dq bs),
                      W.sepConj_left_comm (rwRegionsOwnW W rw') (W.ptsTo _ dq bs)]))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_of_eq (by
                rw [W.sepConj_left_comm (W.ptsTo _ dq bs) (rwRegionsOwnW W rw'),
                    W.sepConj_left_comm (W.ptsTo _ dq bs) (regionsOwnW W ro)])
      | loadPairQ addrIdx =>
          simp only [evalMonadicOps, MProg.readMem32_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw' P' hstep => ?_
          rcases hstep with ⟨bs, hr, hnext⟩ | ⟨dq, bs, R, hlen, hpre, hnext⟩
          · obtain ⟨dq, Rmem, hlen1, hlen2, hsplit, hunsplit⟩ := readStateMem32_soundW (W := W) hr
            refine wpOpsW_step ⟨dq, bs.take 16, bs.drop 16, W.sepConj Rmem P', hlen1, hlen2, ?_, ?_⟩
            · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hsplit)
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_trans
                (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
                (W.entails_trans (W.sepConj_mono_left P' hunsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
          · have hlen1 : (bs.take 16).length = 16 := by simp [hlen]
            have hlen2 : (bs.drop 16).length = 16 := by simp [hlen]
            have hjoin : W.ptsTo (envGet env addrIdx).as64 dq bs =
                W.sepConj (W.ptsTo (envGet env addrIdx).as64 dq (bs.take 16))
                  (W.ptsTo ((envGet env addrIdx).as64 + 16#64) dq (bs.drop 16)) := by
              have h := W.ptsTo_append (addr := (envGet env addrIdx).as64) (dq := dq)
                (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [hlen1, hlen2])
              simpa [List.take_append_drop, hlen1] using h
            refine wpOpsW_step ⟨dq, bs.take 16, bs.drop 16,
              W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R),
              hlen1, hlen2, ?_, ?_⟩
            · refine W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpre)) ?_
              rw [hjoin]
              exact W.entails_of_eq (by
                rw [W.sepConj_assoc (W.ptsTo _ dq (bs.take 16)),
                    W.sepConj_left_comm (regionsOwnW W ro) (W.ptsTo _ dq (bs.take 16)),
                    W.sepConj_left_comm (rwRegionsOwnW W rw') (W.ptsTo _ dq (bs.take 16)),
                    W.sepConj_left_comm (regionsOwnW W ro) (W.ptsTo _ dq (bs.drop 16)),
                    W.sepConj_left_comm (rwRegionsOwnW W rw') (W.ptsTo _ dq (bs.drop 16))])
            · refine wpOpsW.conseq ?_ (ih hnext)
              rw [hjoin]
              exact W.entails_of_eq (by
                rw [W.sepConj_assoc (W.ptsTo _ dq (bs.take 16)),
                    W.sepConj_left_comm (W.ptsTo _ dq (bs.drop 16)) (rwRegionsOwnW W rw'),
                    W.sepConj_left_comm (W.ptsTo _ dq (bs.drop 16)) (regionsOwnW W ro),
                    W.sepConj_left_comm (W.ptsTo _ dq (bs.take 16)) (rwRegionsOwnW W rw'),
                    W.sepConj_left_comm (W.ptsTo _ dq (bs.take 16)) (regionsOwnW W ro)])
      | loadVecN q n addrIdx =>
          simp only [evalMonadicOps, MProg.readMemN_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw' P' hstep => ?_
          rcases hstep with ⟨bs, hr, hnext⟩ | ⟨dq, bs, R, hlen, hpre, hnext⟩
          · obtain ⟨dq, Rmem, hlen, hsplit, hunsplit⟩ := readStateMemN_soundW (W := W) hr
            refine wpOpsW_step ⟨dq, bs, W.sepConj Rmem P', hlen, ?_, ?_⟩
            · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                (W.entails_trans (W.sepConj_mono_left P' hunsplit)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _)))
          · refine wpOpsW_step ⟨dq, bs,
              W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R), hlen, ?_, ?_⟩
            · exact W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpre))
                (W.entails_of_eq (by
                  rw [W.sepConj_left_comm (regionsOwnW W ro) (W.ptsTo _ dq bs),
                      W.sepConj_left_comm (rwRegionsOwnW W rw') (W.ptsTo _ dq bs)]))
            · refine wpOpsW.conseq ?_ (ih hnext)
              exact W.entails_of_eq (by
                rw [W.sepConj_left_comm (W.ptsTo _ dq bs) (rwRegionsOwnW W rw'),
                    W.sepConj_left_comm (W.ptsTo _ dq bs) (regionsOwnW W ro)])
      | store w addrIdx valIdx =>
          simp only [evalMonadicOps, MProg.writeMem_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨rw2, hw, hnext⟩ => ?_
          obtain ⟨Rmem, hsplit, hrecomb⟩ := writeRWRegions_soundW (W := W) hw
          rw [encodeStoreVal_lengthW] at hsplit
          refine wpOpsW_bupd
            (W.entails_trans (W.sepConj_mono_left (W.sepConj (regionsOwnW W ro) P') hsplit)
              (W.entails_trans (W.bupd_frame_r _ _)
                (W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))))) ?_
          refine wpOpsW_step ⟨W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), Or.inl W.entails_refl, ?_⟩
          refine wpOpsW.conseq ?_ (ih hnext)
          exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
            (W.sepConj_mono_left _ hrecomb)
      | storePair64 addrIdx val1Idx val2Idx =>
          simp only [evalMonadicOps, MProg.writeMem_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨rw2, hw, hnext⟩ => ?_
          obtain ⟨Rmem, hsplit, hrecomb⟩ := writeRWRegions_soundW (W := W) hw
          have hlen16 : (AsmCore.leBytes64 (envGet env val1Idx).as64 ++
              AsmCore.leBytes64 (envGet env val2Idx).as64).length = 16 := rfl
          rw [hlen16] at hsplit
          refine wpOpsW_step ⟨W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), ?_, ?_⟩
          · exact W.entails_trans (W.sepConj_mono_left (W.sepConj (regionsOwnW W ro) P') hsplit)
              (W.entails_trans (W.bupd_frame_r _ _)
                (W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))))
          · refine wpOpsW.conseq ?_ (ih hnext)
            have happ := W.ptsTo_append
              (addr := (envGet env addrIdx).as64) (dq := .full)
              (bs1 := AsmCore.leBytes64 (envGet env val1Idx).as64)
              (bs2 := AsmCore.leBytes64 (envGet env val2Idx).as64)
              (by rw [leBytes64_lengthW, leBytes64_lengthW]; omega)
            have h8 : (AsmCore.leBytes64 (envGet env val1Idx).as64).length = 8 := rfl
            rw [h8] at happ
            rw [← W.sepConj_assoc (W.ptsTo _ .full _) (W.ptsTo _ .full _), ← happ,
                ← W.sepConj_assoc (W.ptsTo _ .full _) Rmem]
            exact W.sepConj_mono_left _ hrecomb
      | storeD addrIdx valIdx =>
          simp only [evalMonadicOps, MProg.writeMem_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨rw2, hw, hnext⟩ => ?_
          obtain ⟨Rmem, hsplit, hrecomb⟩ := writeRWRegions_soundW (W := W) hw
          rw [leBytes64_lengthW] at hsplit
          refine wpOpsW_bupd
            (W.entails_trans (W.sepConj_mono_left (W.sepConj (regionsOwnW W ro) P') hsplit)
              (W.entails_trans (W.bupd_frame_r _ _)
                (W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))))) ?_
          refine wpOpsW_step ⟨W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), Or.inl W.entails_refl, ?_⟩
          refine wpOpsW.conseq ?_ (ih hnext)
          exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
            (W.sepConj_mono_left _ hrecomb)
      | storeQ addrIdx valIdx =>
          simp only [evalMonadicOps, MProg.writeMem_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨rw2, hw, hnext⟩ => ?_
          obtain ⟨Rmem, hsplit, hrecomb⟩ := writeRWRegions_soundW (W := W) hw
          rw [leBytes128_lengthW] at hsplit
          refine wpOpsW_bupd
            (W.entails_trans (W.sepConj_mono_left (W.sepConj (regionsOwnW W ro) P') hsplit)
              (W.entails_trans (W.bupd_frame_r _ _)
                (W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))))) ?_
          refine wpOpsW_step ⟨W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), Or.inl W.entails_refl, ?_⟩
          refine wpOpsW.conseq ?_ (ih hnext)
          exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
            (W.sepConj_mono_left _ hrecomb)
      | storePairQ addrIdx val1Idx val2Idx =>
          simp only [evalMonadicOps, MProg.writeMem_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨rw2, hw, hnext⟩ => ?_
          obtain ⟨Rmem, hsplit, hrecomb⟩ := writeRWRegions_soundW (W := W) hw
          have hlen32 : (AsmCore.leBytes128 (envGet env val1Idx).as128 ++
              AsmCore.leBytes128 (envGet env val2Idx).as128).length = 32 := rfl
          rw [hlen32] at hsplit
          refine wpOpsW_step ⟨W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), ?_, ?_⟩
          · exact W.entails_trans (W.sepConj_mono_left (W.sepConj (regionsOwnW W ro) P') hsplit)
              (W.entails_trans (W.bupd_frame_r _ _)
                (W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))))
          · refine wpOpsW.conseq ?_ (ih hnext)
            have happ := W.ptsTo_append
              (addr := (envGet env addrIdx).as64) (dq := .full)
              (bs1 := AsmCore.leBytes128 (envGet env val1Idx).as128)
              (bs2 := AsmCore.leBytes128 (envGet env val2Idx).as128)
              (by rw [leBytes128_lengthW, leBytes128_lengthW]; omega)
            have h16 : (AsmCore.leBytes128 (envGet env val1Idx).as128).length = 16 := rfl
            rw [h16] at happ
            rw [← W.sepConj_assoc (W.ptsTo _ .full _) (W.ptsTo _ .full _), ← happ,
                ← W.sepConj_assoc (W.ptsTo _ .full _) Rmem]
            exact W.sepConj_mono_left _ hrecomb
      | storeVecN q addrIdx valIdxs =>
          simp only [evalMonadicOps, MProg.writeMem_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨rw2, hw, hnext⟩ => ?_
          obtain ⟨Rmem, hsplit, hrecomb⟩ := writeRWRegions_soundW (W := W) hw
          have hlenV : (encodeVecN q (envGetList env valIdxs)).length =
              valIdxs.length * (if q then 16 else 8) := by
            rw [length_encodeVecN]
            have hglen : ∀ ls : List Nat, (envGetList env ls).length = ls.length := by
              intro ls; induction ls with
              | nil => rfl
              | cons _ _ ihl => simp [envGetList, ihl]
            rw [hglen]
          rw [hlenV] at hsplit
          refine wpOpsW_bupd
            (W.entails_trans (W.sepConj_mono_left (W.sepConj (regionsOwnW W ro) P') hsplit)
              (W.entails_trans (W.bupd_frame_r _ _)
                (W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))))) ?_
          refine wpOpsW_step ⟨W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), Or.inl W.entails_refl, ?_⟩
          refine wpOpsW.conseq ?_ (ih hnext)
          exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
            (W.sepConj_mono_left _ hrecomb)
      | loadAtomic w out64 addrIdx =>
          simp only [evalMonadicOps, MProg.readAtomic_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw' P' ⟨bs, hal, hr, hnext⟩ => ?_
          obtain ⟨dq, Rmem, hlen, hsplit, hunsplit⟩ := readStateMem_soundW (W := W) hr
          refine wpOpsW_step ⟨hal, dq, bs, W.sepConj Rmem P', hlen, ?_, ?_⟩
          · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
              (W.entails_trans (W.sepConj_mono_left P' hsplit)
                (W.entails_of_eq (W.sepConj_assoc _ _ _)))
          · refine wpOpsW.conseq ?_ (ih hnext)
            exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
              (W.entails_trans (W.sepConj_mono_left P' hunsplit)
                (W.entails_of_eq (W.sepConj_assoc _ _ _)))
      | storeAtomic w addrIdx valIdx =>
          simp only [evalMonadicOps, MProg.writeAtomic_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨rw2, hal, hlen, hw, hnext⟩ => ?_
          obtain ⟨Rmem, hsplit, hrecomb⟩ := writeRWRegions_soundW (W := W) hw
          rw [hlen] at hsplit
          refine wpOpsW_step ⟨hal, W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), ?_, ?_⟩
          · exact W.entails_trans (W.sepConj_mono_left (W.sepConj (regionsOwnW W ro) P') hsplit)
              (W.entails_trans (W.bupd_frame_r _ _)
                (W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))))
          · refine wpOpsW.conseq ?_ (ih hnext)
            exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
              (W.sepConj_mono_left _ hrecomb)
      | atomicRmw op w out64 addrIdx valIdx =>
          simp only [evalMonadicOps, MProg.atomicRmwOp_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨oldBs, rw2, hal, hr, hw, hnext⟩ => ?_
          rw [encodeAtomicRmwBytes_i64_as64W] at hw
          obtain ⟨Rmem, hlenOld, hsplit, _, hupd⟩ :=
            readWriteRWRegions_soundW (W := W) hr (encodeAtomicRmwBytes_lengthW op w oldBs _) hw
          refine wpOpsW_step ⟨hal, oldBs, W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), hlenOld, ?_, ?_⟩
          · exact W.entails_trans (W.sepConj_mono_left _ hsplit)
              (W.entails_of_eq (W.sepConj_assoc _ _ _))
          · refine wpOpsW.conseq ?_ (ih hnext)
            exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
              (W.sepConj_mono_left _ hupd)
      | cas w out64 addrIdx cmpIdx newValIdx =>
          simp only [evalMonadicOps, MProg.casOp_bind] at hok
          refine mprogOkW_lift_wpOpsW hok fun rw1 P' ⟨oldBs, rw2, hal, hr, hw, hnext⟩ => ?_
          rw [encodeCasBytes_i64_as64W] at hw
          obtain ⟨_, hlenOld0, _, _⟩ := readRWRegions_soundW (W := W) hr
          obtain ⟨Rmem, hlenOld, hsplit, _, hupd⟩ :=
            readWriteRWRegions_soundW (W := W) hr (encodeCasBytes_lengthW hlenOld0 _ _) hw
          refine wpOpsW_step ⟨hal, oldBs, W.sepConj Rmem (W.sepConj (regionsOwnW W ro) P'), hlenOld, ?_, ?_⟩
          · exact W.entails_trans (W.sepConj_mono_left _ hsplit)
              (W.entails_of_eq (W.sepConj_assoc _ _ _))
          · refine wpOpsW.conseq ?_ (ih hnext)
            exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
              (W.sepConj_mono_left _ hupd)
      | stxr w addrIdx valIdx =>
          simp only [evalMonadicOps, MProg.stxrOp_bind] at hok
          refine mprogOkW_lift_wpOpsW hok
            fun rw1 P' ⟨fuel, oldBs, rw2, R, hal, hlen, hr, hw, hfuel, hnextS, hnextF⟩ => ?_
          obtain ⟨Rmem, hlenOld, hsplit, hrest, hupd⟩ :=
            readWriteRWRegions_soundW (W := W) hr hlen hw
          refine wpOpsW_step ⟨hal, fuel, oldBs, W.sepConj Rmem (W.sepConj (regionsOwnW W ro) R),
              hlenOld, ?_, ?_, ?_⟩
          · refine W.entails_trans
              (W.sepConj_mono hsplit (W.sepConj_mono_right (regionsOwnW W ro) hfuel)) ?_
            exact W.entails_of_eq (by
              rw [W.sepConj_assoc, W.sepConj_left_comm (regionsOwnW W ro) (W.exclFuel fuel),
                  W.sepConj_left_comm Rmem (W.exclFuel fuel)])
          · refine wpOpsW.conseq ?_ (ih hnextS)
            refine W.entails_trans ?_ (W.sepConj_mono_left _ hupd)
            exact W.entails_of_eq (by
              rw [W.sepConj_left_comm (W.exclFuel fuel) Rmem,
                  W.sepConj_left_comm (W.exclFuel fuel) (regionsOwnW W ro),
                  ← W.sepConj_assoc (W.ptsTo _ .full _) Rmem])
          · intro hpos
            refine wpOpsW.conseq ?_ (ih (hnextF hpos))
            refine W.entails_trans ?_ (W.sepConj_mono_left _ hrest)
            exact W.entails_of_eq (by
              rw [W.sepConj_left_comm (W.exclFuel (fuel - 1)) Rmem,
                  W.sepConj_left_comm (W.exclFuel (fuel - 1)) (regionsOwnW W ro),
                  ← W.sepConj_assoc (W.ptsTo _ .full _) Rmem])
      | call sym argIdxs retCount vretCount =>
          cases vretCount with
          | zero =>
              simp only [evalMonadicOps, MProg.call_bind] at hok
              refine mprogOkW_lift_wpOpsW hok fun rw' P' ⟨spec, R, rwOf, pOf, hc, hpre, hpost, hnext⟩ => ?_
              refine wpOpsW_bupd hpre ?_
              refine wpOpsW_step ⟨spec, R, hc, W.entails_refl, ?_⟩
              intro retVals hlen hvals
              exact wpOpsW_bupd (hpost retVals hlen hvals) (ih (hnext retVals hlen hvals))
          | succ _ =>
              simp only [evalMonadicOps, MProg.fail_bind] at hok
              exact mprogOkW_lift_wpOpsW hok fun _ _ h => False.elim h
      | callIndirect targetIdx argIdxs retCount isSret vargCount vretCount =>
          cases vargCount with
          | zero =>
              cases vretCount with
              | zero =>
                  cases isSret with
                  | false =>
                      simp only [evalMonadicOps, MProg.callIndirect_bind] at hok
                      refine mprogOkW_lift_wpOpsW hok fun rw' P' ⟨spec, R, rwOf, pOf, hc, hsret, hpre, hpost, hnext⟩ => ?_
                      refine wpOpsW_bupd hpre ?_
                      refine wpOpsW_step ⟨spec, R, hc, hsret, W.entails_refl, ?_⟩
                      intro retVals hlen hvals
                      exact wpOpsW_bupd (hpost retVals hlen hvals) (ih (hnext retVals hlen hvals))
                  | true =>
                      simp only [evalMonadicOps, MProg.callIndirectSret_bind] at hok
                      refine mprogOkW_lift_wpOpsW hok fun rw' P' ⟨spec, R, rwOf, pOf, hc, hsret, hpre, hpost, hnext⟩ => ?_
                      refine wpOpsW_bupd hpre ?_
                      refine wpOpsW_step ⟨spec, R, hc, hsret, W.entails_refl, ?_⟩
                      intro retVals hlen hvals
                      exact wpOpsW_bupd (hpost retVals hlen hvals) (ih (hnext retVals hlen hvals))
              | succ _ =>
                  simp only [evalMonadicOps, MProg.fail_bind] at hok
                  exact mprogOkW_lift_wpOpsW hok fun _ _ h => False.elim h
          | succ _ =>
              simp only [evalMonadicOps, MProg.fail_bind] at hok
              exact mprogOkW_lift_wpOpsW hok fun _ _ h => False.elim h

private theorem mprogOkW_fail_irReachesW {W : VDecWorld}
    {fn : IRFn} {callees : CalleeEnvW W} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {tailPost post irTailPost : List Val → W.Prop_}
    {tailReclaim : Option W.Prop_}
    {α : Type} {bid : BlockId} {args : List Val}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost (.fail : MProg α) rw P Q tailReclaim) :
    IRReachesW W fn callees ab post bid args
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) irTailPost := by
  generalize hp : (MProg.fail : MProg α) = p at hok
  induction hok with
  | ret _ => cases hp
  | undef64 _ => cases hp
  | readMem _ _ => cases hp
  | readMemPtsTo _ _ _ => cases hp
  | readMem16 _ _ => cases hp
  | readMem16PtsTo _ _ _ => cases hp
  | readMem32 _ _ => cases hp
  | readMem32PtsTo _ _ _ => cases hp
  | readMemN _ _ => cases hp
  | readMemNPtsTo _ _ _ => cases hp
  | writeMem _ _ => cases hp
  | readAtomic _ _ _ => cases hp
  | writeAtomic _ _ _ _ => cases hp
  | atomicRmwOp _ _ _ _ => cases hp
  | casOp _ _ _ _ => cases hp
  | stxrOp _ _ _ _ _ _ _ => cases hp
  | call _ _ _ _ => cases hp
  | callIndirect _ _ _ _ _ => cases hp
  | callIndirectSret _ _ _ _ _ => cases hp
  | tailCall _ _ _ => cases hp
  | tailCallIndirect _ _ _ _ => cases hp
  | callNoRet _ _ _ => cases hp
  | bupd hupd _ ih => exact .bupd hupd (ih hp)
  | pure_left _ ih =>
      rw [← W.sepConj_assoc, W.sepConj_comm (W.sepConj (rwRegionsOwnW W _) (regionsOwnW W ro)),
          W.sepConj_assoc]
      exact .pure_left fun hφ =>
        .conseq (W.entails_of_eq (by rw [W.sepConj_comm, W.sepConj_assoc])) (ih hφ hp)
  | exists_left _ ih =>
      rw [← W.sepConj_assoc, W.sepExists_sepConj_r]
      exact .exists_left fun x =>
        .conseq (W.entails_of_eq (W.sepConj_assoc _ _ _)) (ih x hp)
  | materialize_uninit addr len _ ih =>
      refine IRReachesW.materialize_uninit_pre addr len
        (W.entails_of_eq (by
          rw [W.sepConj_left_comm (regionsOwnW W ro) (W.ptsToUninit addr len),
              W.sepConj_left_comm (rwRegionsOwnW W _) (W.ptsToUninit addr len)]))
        fun bs hbs => ?_
      exact .conseq
        (W.entails_of_eq (by
          rw [W.sepConj_left_comm (W.ptsTo addr .full bs) (rwRegionsOwnW W _),
              W.sepConj_left_comm (W.ptsTo addr .full bs) (regionsOwnW W ro)]))
        (ih bs hbs hp)

/-- General once-and-for-all soundness of `evalMonadicFuel` into `VDec.IR.IRReachesW W`. -/
theorem evalMonadicFuel_sound_tailW {W : VDecWorld}
    {fn : IRFn} {callees : CalleeEnvW W} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {tailPost post irTailPost : List Val → W.Prop_}
    {fuel : Nat} {bid : BlockId} {args : List Val}
    {rw : List RWRegion} {P : W.Prop_} {Q : List Val → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost
      (evalMonadicFuel fn callees.symAddr ab fuel bid args) rw P Q
      (allocaTailReclaimW W ab fn.allocas))
    (hpost : ∀ rv rw', W.Entails (Q rv rw') (W.bupd (post rv)))
    (htail : ∀ rv, W.Entails (tailPost rv)
      (match fn.allocas with
      | [] => post rv
      | _ :: _ => irTailPost rv)) :
    IRReachesW W fn callees ab post bid args
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) irTailPost := by
  induction fuel generalizing bid args rw P with
  | zero => exact mprogOkW_fail_irReachesW hok
  | succ fuel ih =>
      rw [evalMonadicFuel_succ] at hok
      cases hblk : fn.blocks[bid]? with
      | none =>
          simp only [hblk] at hok
          exact mprogOkW_fail_irReachesW hok
      | some blk =>
          simp only [hblk] at hok
          refine IRReachesW.step hblk ?_
          refine evalMonadicOps_soundW hok fun env' rw' P' hkTerm => ?_
          cases hterm : blk.term with
          | ret vs =>
              simp only [hterm] at hkTerm
              refine mprogOkW_lift_wpOpsW hkTerm fun rw1 P1 hret => ?_
              exact wpOpsW.nil (W.entails_trans hret (W.bupd_bind (hpost _ _)))
          | jump tgt jargs =>
              simp only [hterm] at hkTerm
              exact wpOpsW.nil (ih hkTerm)
          | condBr c tTgt tArgs fTgt fArgs =>
              simp only [hterm] at hkTerm
              refine wpOpsW.nil ⟨fun ht => ?_, fun hf => ?_⟩
              · simp only [ht, ↓reduceIte] at hkTerm; exact ih hkTerm
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hkTerm; exact ih hkTerm
          | switch scrut cases =>
              simp only [hterm] at hkTerm
              cases hsw : lookupSwitch (envGet env' scrut).as64 cases with
              | none =>
                  simp only [hsw] at hkTerm
                  exact mprogOkW_lift_wpOpsW hkTerm fun _ _ h => False.elim h
              | some arm =>
                  rcases arm with ⟨tgt, jargs⟩
                  simp only [hsw] at hkTerm
                  exact wpOpsW.nil (wpSwitchW_of_lookupSwitch hsw (ih hkTerm))
          | tailCall sym argIdxs =>
              simp only [hterm] at hkTerm
              refine mprogOkW_lift_wpOpsW hkTerm fun rw1 P1 ⟨spec, R, hc, hpre, hret⟩ => ?_
              refine wpOpsW_bupd hpre (wpOpsW.nil ?_)
              simp only [wpTermW]
              cases hall : fn.allocas with
              | nil =>
                  simp only [tailPreWithW]
                  exact ⟨spec, R, callees.hasCall_to_tail _ _ hc, W.entails_refl, fun rv =>
                    W.entails_trans (hret rv)
                      (W.bupd_mono (by simpa only [hall] using htail rv))⟩
              | cons sz rest =>
                  simp only [tailPreWithW]
                  exact ⟨spec, R, callees.hasCall_to_tail _ _ hc, W.entails_refl, fun rv =>
                    W.entails_trans (hret rv)
                      (W.bupd_mono (by simpa only [hall] using htail rv))⟩
          | tailCallIndirect tgt argIdxs vargCount vretCount =>
              cases vargCount with
              | zero =>
                  cases vretCount with
                  | zero =>
                      simp only [hterm] at hkTerm
                      refine mprogOkW_lift_wpOpsW hkTerm fun rw1 P1 ⟨spec, R, hc, hsret, hpre, hret⟩ => ?_
                      refine wpOpsW_bupd hpre (wpOpsW.nil ?_)
                      simp only [wpTermW]
                      cases hall : fn.allocas with
                      | nil =>
                          simp only [tailPreWithW]
                          exact ⟨spec, R, hc, hsret, W.entails_refl, fun rv =>
                            W.entails_trans (hret rv)
                              (W.bupd_mono (by simpa only [hall] using htail rv))⟩
                      | cons sz rest =>
                          simp only [tailPreWithW]
                          exact ⟨spec, R, hc, hsret, W.entails_refl, fun rv =>
                            W.entails_trans (hret rv)
                              (W.bupd_mono (by simpa only [hall] using htail rv))⟩
                  | succ _ =>
                      simp only [hterm] at hkTerm
                      exact mprogOkW_lift_wpOpsW hkTerm fun _ _ h => False.elim h
              | succ _ =>
                  simp only [hterm] at hkTerm
                  exact mprogOkW_lift_wpOpsW hkTerm fun _ _ h => False.elim h
          | callNoRet sym argIdxs =>
              simp only [hterm] at hkTerm
              refine mprogOkW_lift_wpOpsW hkTerm fun rw1 P1 ⟨spec, R, hc, hpre, hfalse⟩ => ?_
              refine wpOpsW_bupd hpre (wpOpsW.nil ?_)
              exact ⟨spec, R, hc, W.entails_refl, hfalse⟩
          | unreachable =>
              simp only [hterm] at hkTerm
              exact mprogOkW_lift_wpOpsW hkTerm fun _ _ h => False.elim h

/-- Once-and-for-all soundness of `evalMonadicFuel` into `VDec.IR.IRReachesW W`. -/
theorem evalMonadicFuel_soundW {W : VDecWorld}
    {fn : IRFn} {callees : CalleeEnvW W} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {tailPost post : List Val → W.Prop_}
    {fuel : Nat} {bid : BlockId} {args : List Val}
    {rw : List RWRegion} {P : W.Prop_} {Q : List Val → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost
      (evalMonadicFuel fn callees.symAddr ab fuel bid args) rw P Q
      (allocaTailReclaimW W ab fn.allocas))
    (hpost : ∀ rv rw', W.Entails (Q rv rw') (W.bupd (post rv)))
    (htail : ∀ rv, W.Entails (tailPost rv)
      (match fn.allocas with
      | [] => post rv
      | _ :: _ => tailPost rv)) :
    IRReachesW W fn callees ab post bid args
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (match fn.allocas with | [] => post | _ :: _ => tailPost) :=
  evalMonadicFuel_sound_tailW hok hpost (fun rv => by
    cases hall : fn.allocas <;> simpa only [hall] using htail rv)

end VDec.Extract
