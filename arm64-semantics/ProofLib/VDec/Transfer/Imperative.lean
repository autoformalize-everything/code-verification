/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.ImperativeCore
public import ProofLib.VDec.Extract.MonadicSound
public import ProofLib.VDec.High.Lens

/-!
# Structured Mutable Imperative Combinators over `MProg` (`VDec.Transfer.Imperative`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Re-exports `VDec.Transfer.ImperativeCore` together with the ARM64 lowering bridge
  `mprogOk_ofW` and ARM64 specializations over `VDec.Extract.MProgOk`.
-/

public section

set_option autoImplicit false

namespace VDec.Extract

open Arm64 AtomSep VDec.IR

private theorem mprogOk_ofW_aux {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → arm64VDecWorld.Prop_} {tailReclaim : Option arm64VDecWorld.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : arm64VDecWorld.Prop_}
    {Q : α → List RWRegion → arm64VDecWorld.Prop_}
    (hok : MProgOkW arm64VDecWorld callees.toW ro tailPost p rw P Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim := by
  induction hok with
  | ret h =>
      refine .ret ?_
      rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h
  | undef64 _ ih => exact .undef64 ih
  | readMem hr _ ih => exact .readMem hr ih
  | readMemPtsTo hlen hpre _ ih => exact .readMemPtsTo hlen hpre ih
  | readMem16 hr _ ih => exact .readMem16 hr ih
  | readMem16PtsTo hlen hpre _ ih => exact .readMem16PtsTo hlen hpre ih
  | readMem32 hr _ ih => exact .readMem32 hr ih
  | readMem32PtsTo hlen hpre _ ih => exact .readMem32PtsTo hlen hpre ih
  | readMemN hr _ ih => exact .readMemN hr ih
  | readMemNPtsTo hlen hpre _ ih => exact .readMemNPtsTo hlen hpre ih
  | writeMem hw _ ih => exact .writeMem hw ih
  | readAtomic hal hr _ ih => exact .readAtomic hal hr ih
  | writeAtomic hal hlen hw _ ih => exact .writeAtomic hal hlen hw ih
  | atomicRmwOp hal hr hw _ ih => exact .atomicRmwOp hal hr hw ih
  | casOp hal hr hw _ ih => exact .casOp hal hr hw ih
  | stxrOp hal hlen hr hw hfuel _ _ ihS ihF => exact .stxrOp hal hlen hr hw hfuel ihS ihF
  | call hc hpre hpost _ ih =>
      refine .call (spec := IRCallSpecW.ofW _) hc
        (by rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hpre)
        (fun rv hlen hall => by
          have hp := hpost rv hlen hall
          rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hp)
        ih
  | callIndirect hc hsret hpre hpost _ ih =>
      refine .callIndirect (spec := IRCallSpecW.ofW _) hc
        (by rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hpre)
        (fun rv hlen hall => by
          have hp := hpost rv hlen hall
          rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hp)
        ih hsret
  | callIndirectSret hc hsret hpre hpost _ ih =>
      refine .callIndirectSret (spec := IRCallSpecW.ofW _) hc
        (by rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hpre)
        (fun rv hlen hall => by
          have hp := hpost rv hlen hall
          rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hp)
        ih hsret
  | tailCall hc hpre hret =>
      refine .tailCall (spec := IRCallSpecW.ofW _) hc ?_ hret
      rw [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hpre
      cases tailReclaim <;> exact hpre
  | tailCallIndirect hc hsret hpre hret =>
      refine .tailCallIndirect (spec := IRCallSpecW.ofW _) hc ?_ hret hsret
      rw [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hpre
      cases tailReclaim <;> exact hpre
  | callNoRet hc hpre hfalse =>
      refine .callNoRet (spec := IRCallSpecW.ofW _) hc
        (by rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hpre) hfalse
  | bupd hupd _ ih =>
      refine .bupd ?_ ih
      rwa [rwRegionsOwnW_arm64_eq, rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hupd
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih

/-- Lower an `MProgOkW arm64VDecWorld` derivation back to ARM64 `MProgOk`. -/
theorem mprogOk_ofW {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hok : MProgOkW arm64VDecWorld callees.toW ro tailPost p rw P Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprogOk_ofW_aux hok


end VDec.Extract

namespace VDec.Transfer

open Arm64 AtomSep VDec.IR VDec.Extract VDec.High

/-! ## ARM64 Hoare-Logic Specializations over `VDec.Extract.MProgOk` -/

/-! ### Typed Field & Slice Read/Write Rules (ARM64) -/

/-- General `MProgOk` continuation rule for `readFieldM` via `VDec.High.readFieldRW`. -/
theorem MProgOk.readFieldM_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {l : FieldLens α} {base : BitVec 64} {k : α → MProg β}
    {rw : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp} {v : α}
    (hread : readFieldRW l (sepRegionsToMem ro) rw base = some v)
    (hk : MProgOk callees ro tailPost (k v) rw P Q tailReclaim) :
    MProgOk callees ro tailPost ((Transfer.readFieldM l base).bind k) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.readFieldM_bind hread (mprogOk_toW hk))

/-- Standalone `MProgOk` rule for `readFieldM` via `VDec.High.readFieldRW`. -/
theorem MProgOk.readFieldM {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {l : FieldLens α} {base : BitVec 64}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp} {v : α}
    (hread : readFieldRW l (sepRegionsToMem ro) rw base = some v)
    (hpost : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢ |==> Q v rw) :
    MProgOk callees ro tailPost (Transfer.readFieldM l base) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.readFieldM (W := arm64VDecWorld) (callees := callees.toW) hread
    (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))

/-- Head-region `MProgOk` continuation rule for `readFieldM`. -/
theorem MProgOk.readFieldM_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {l : FieldLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {k : α → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp} {v : α}
    (hbnd : l.off + l.width.bytes ≤ obs.length)
    (hoff : l.off < 2 ^ 64)
    (hval : readOptField l obs = some v)
    (hk : MProgOk callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((Transfer.readFieldM l base).bind k) ((base, obs) :: rest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.readFieldM_head_bind hbnd hoff hval (mprogOk_toW hk))

/-- Head-region standalone `MProgOk` rule for `readFieldM`. -/
theorem MProgOk.readFieldM_head {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {l : FieldLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp} {v : α}
    (hbnd : l.off + l.width.bytes ≤ obs.length)
    (hoff : l.off < 2 ^ 64)
    (hval : readOptField l obs = some v)
    (hpost : rwRegionsOwn ((base, obs) :: rest) ∗ regionsOwn ro ∗ P ⊢ |==>
      Q v ((base, obs) :: rest)) :
    MProgOk callees ro tailPost (Transfer.readFieldM l base) ((base, obs) :: rest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.readFieldM_head (W := arm64VDecWorld) (callees := callees.toW)
    hbnd hoff hval (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))

/-- General `MProgOk` continuation rule for `writeFieldM` via `VDec.High.writeFieldRW`. -/
theorem MProgOk.writeFieldM_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {l : FieldLens α} {base : BitVec 64} {v : α} {k : Unit → MProg β}
    {rw rw' : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hwrite : writeFieldRW l rw base v = some rw')
    (hk : MProgOk callees ro tailPost (k ()) rw' P Q tailReclaim) :
    MProgOk callees ro tailPost ((Transfer.writeFieldM l base v).bind k) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.writeFieldM_bind hwrite (mprogOk_toW hk))

/-- Standalone `MProgOk` rule for `writeFieldM` via `VDec.High.writeFieldRW`. -/
theorem MProgOk.writeFieldM {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {l : FieldLens α} {base : BitVec 64} {v : α}
    {rw rw' : List RWRegion} {P : SepProp} {Q : Unit → List RWRegion → SepProp}
    (hwrite : writeFieldRW l rw base v = some rw')
    (hpost : rwRegionsOwn rw' ∗ regionsOwn ro ∗ P ⊢ |==> Q () rw') :
    MProgOk callees ro tailPost (Transfer.writeFieldM l base v) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.writeFieldM (W := arm64VDecWorld) (callees := callees.toW) hwrite
    (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))

/-- Head-region `MProgOk` continuation rule for `writeFieldM`. -/
theorem MProgOk.writeFieldM_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {l : FieldLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {v : α} {k : Unit → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hbnd : l.off + l.width.bytes ≤ obs.length)
    (hoff : l.off < 2 ^ 64)
    (hk : MProgOk callees ro tailPost (k ()) ((base, writeOptField l obs v) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((Transfer.writeFieldM l base v).bind k) ((base, obs) :: rest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.writeFieldM_head_bind hbnd hoff (mprogOk_toW hk))

/-- Head-region standalone `MProgOk` rule for `writeFieldM`. -/
theorem MProgOk.writeFieldM_head {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {l : FieldLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {v : α}
    {P : SepProp} {Q : Unit → List RWRegion → SepProp}
    (hbnd : l.off + l.width.bytes ≤ obs.length)
    (hoff : l.off < 2 ^ 64)
    (hpost : rwRegionsOwn ((base, writeOptField l obs v) :: rest) ∗ regionsOwn ro ∗ P ⊢ |==>
      Q () ((base, writeOptField l obs v) :: rest)) :
    MProgOk callees ro tailPost (Transfer.writeFieldM l base v) ((base, obs) :: rest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.writeFieldM_head (W := arm64VDecWorld) (callees := callees.toW)
    hbnd hoff (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))

/-- General `MProgOk` continuation rule for bounds-checked `ArrayLens` reads via `readElemRW`. -/
theorem MProgOk.readElemM_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat} {k : α → MProg β}
    {rw : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp} {v : α}
    (hread : readElemRW arr (sepRegionsToMem ro) rw base idx = some v)
    (hk : MProgOk callees ro tailPost (k v) rw P Q tailReclaim) :
    MProgOk callees ro tailPost ((Transfer.readElemM arr base idx).bind k) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.readElemM_bind hread (mprogOk_toW hk))

/-- Standalone `MProgOk` Hoare rule for bounds-checked `ArrayLens` reads (`readElemM`). -/
theorem readElemM_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp} {v : α}
    (hread : readElemRW arr (sepRegionsToMem ro) rw base idx = some v)
    (hpost : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢ |==> Q v rw) :
    MProgOk callees ro tailPost (Transfer.readElemM arr base idx) rw P Q tailReclaim :=
  mprogOk_ofW (readElemM_okW (W := arm64VDecWorld) (callees := callees.toW) hread
    (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))

/-- Alias for `readElemM_ok` matching `MProgOk.readFieldM` dot-notation. -/
theorem MProgOk.readElemM {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp} {v : α}
    (hread : readElemRW arr (sepRegionsToMem ro) rw base idx = some v)
    (hpost : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢ |==> Q v rw) :
    MProgOk callees ro tailPost (Transfer.readElemM arr base idx) rw P Q tailReclaim :=
  readElemM_ok hread hpost

/-- Head-region `MProgOk` continuation rule for bounds-checked `ArrayLens` reads. -/
theorem MProgOk.readElemM_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {arr : ArrayLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {idx : Nat} {k : α → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp} {v : α}
    (htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length)
    (htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64)
    (hval : readOptElem arr obs idx = some v)
    (hk : MProgOk callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((Transfer.readElemM arr base idx).bind k)
      ((base, obs) :: rest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.readElemM_head_bind htotal htotal64 hval (mprogOk_toW hk))

/-- Head-region standalone `MProgOk` rule for bounds-checked `ArrayLens` reads. -/
theorem MProgOk.readElemM_head {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {idx : Nat}
    {P : SepProp} {Q : α → List RWRegion → SepProp} {v : α}
    (htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length)
    (htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64)
    (hval : readOptElem arr obs idx = some v)
    (hpost : rwRegionsOwn ((base, obs) :: rest) ∗ regionsOwn ro ∗ P ⊢ |==>
      Q v ((base, obs) :: rest)) :
    MProgOk callees ro tailPost (Transfer.readElemM arr base idx) ((base, obs) :: rest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.readElemM_head (W := arm64VDecWorld) (callees := callees.toW)
    htotal htotal64 hval (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))

/-- General `MProgOk` continuation rule for bounds-checked `ArrayLens` writes via `writeElemRW`. -/
theorem MProgOk.writeElemM_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat} {v : α} {k : Unit → MProg β}
    {rw rw' : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hwrite : writeElemRW arr rw base idx v = some rw')
    (hk : MProgOk callees ro tailPost (k ()) rw' P Q tailReclaim) :
    MProgOk callees ro tailPost ((Transfer.writeElemM arr base idx v).bind k) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.writeElemM_bind hwrite (mprogOk_toW hk))

/-- Standalone `MProgOk` Hoare rule for bounds-checked `ArrayLens` writes (`writeElemM`). -/
theorem writeElemM_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat} {v : α}
    {rw rw' : List RWRegion} {P : SepProp} {Q : Unit → List RWRegion → SepProp}
    (hwrite : writeElemRW arr rw base idx v = some rw')
    (hpost : rwRegionsOwn rw' ∗ regionsOwn ro ∗ P ⊢ |==> Q () rw') :
    MProgOk callees ro tailPost (Transfer.writeElemM arr base idx v) rw P Q tailReclaim :=
  mprogOk_ofW (writeElemM_okW (W := arm64VDecWorld) (callees := callees.toW) hwrite
    (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))

/-- Alias for `writeElemM_ok` matching `MProgOk.writeFieldM` dot-notation. -/
theorem MProgOk.writeElemM {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {idx : Nat} {v : α}
    {rw rw' : List RWRegion} {P : SepProp} {Q : Unit → List RWRegion → SepProp}
    (hwrite : writeElemRW arr rw base idx v = some rw')
    (hpost : rwRegionsOwn rw' ∗ regionsOwn ro ∗ P ⊢ |==> Q () rw') :
    MProgOk callees ro tailPost (Transfer.writeElemM arr base idx v) rw P Q tailReclaim :=
  writeElemM_ok hwrite hpost

/-- Head-region `MProgOk` continuation rule for bounds-checked `ArrayLens` writes. -/
theorem MProgOk.writeElemM_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {arr : ArrayLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {idx : Nat} {v : α} {k : Unit → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hidx : idx < arr.count)
    (htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length)
    (htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64)
    (hk : MProgOk callees ro tailPost (k ())
      ((base, writeOptField (arr.elemAt idx) obs v) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((Transfer.writeElemM arr base idx v).bind k)
      ((base, obs) :: rest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.writeElemM_head_bind hidx htotal htotal64 (mprogOk_toW hk))

/-- Head-region standalone `MProgOk` rule for bounds-checked `ArrayLens` writes. -/
theorem MProgOk.writeElemM_head {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {arr : ArrayLens α} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    {rest : List RWRegion} {idx : Nat} {v : α}
    {P : SepProp} {Q : Unit → List RWRegion → SepProp}
    (hidx : idx < arr.count)
    (htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length)
    (htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64)
    (hpost : rwRegionsOwn ((base, writeOptField (arr.elemAt idx) obs v) :: rest) ∗
      regionsOwn ro ∗ P ⊢ |==>
      Q () ((base, writeOptField (arr.elemAt idx) obs v) :: rest)) :
    MProgOk callees ro tailPost (Transfer.writeElemM arr base idx v) ((base, obs) :: rest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.writeElemM_head (W := arm64VDecWorld) (callees := callees.toW)
    hidx htotal htotal64 (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))

/-- Head-region continuation rule for `readElem8M`. -/
theorem MProgOk.readElem8M_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 8} {k : BitVec 8 → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hi : i + 1 ≤ obs.length) (hoff : i < 2 ^ 64)
    (hval : readElem8 obs i = some v)
    (hk : MProgOk callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((readElem8M base i).bind k) ((base, obs) :: rest) P Q tailReclaim :=
  MProgOk.readFieldM_head_bind (l := FieldLens.u8 i) hi hoff hval hk

/-- Head-region continuation rule for `writeElem8M`. -/
theorem MProgOk.writeElem8M_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 8} {k : Unit → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hi : i + 1 ≤ obs.length) (hoff : i < 2 ^ 64)
    (hk : MProgOk callees ro tailPost (k ()) ((base, writeElem8 obs i v) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((writeElem8M base i v).bind k) ((base, obs) :: rest) P Q tailReclaim :=
  MProgOk.writeFieldM_head_bind (l := FieldLens.u8 i) hi hoff hk

/-- Head-region continuation rule for `readElem32M`. -/
theorem MProgOk.readElem32M_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 32} {k : BitVec 32 → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hi : 4 * i + 4 ≤ obs.length) (hoff : 4 * i < 2 ^ 64)
    (hval : readElem32 obs i = some v)
    (hk : MProgOk callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((readElem32M base i).bind k) ((base, obs) :: rest) P Q tailReclaim :=
  MProgOk.readFieldM_head_bind (l := FieldLens.u32 (4 * i)) hi hoff hval hk

/-- Head-region continuation rule for `writeElem32M`. -/
theorem MProgOk.writeElem32M_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 32} {k : Unit → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hi : 4 * i + 4 ≤ obs.length) (hoff : 4 * i < 2 ^ 64)
    (hk : MProgOk callees ro tailPost (k ()) ((base, writeElem32 obs i v) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((writeElem32M base i v).bind k) ((base, obs) :: rest) P Q tailReclaim :=
  MProgOk.writeFieldM_head_bind (l := FieldLens.u32 (4 * i)) hi hoff hk

/-- Head-region continuation rule for `readElem64M`. -/
theorem MProgOk.readElem64M_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 64} {k : BitVec 64 → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hi : 8 * i + 8 ≤ obs.length) (hoff : 8 * i < 2 ^ 64)
    (hval : readElem64 obs i = some v)
    (hk : MProgOk callees ro tailPost (k v) ((base, obs) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((readElem64M base i).bind k) ((base, obs) :: rest) P Q tailReclaim :=
  MProgOk.readFieldM_head_bind (l := FieldLens.u64 (8 * i)) hi hoff hval hk

/-- Head-region continuation rule for `writeElem64M`. -/
theorem MProgOk.writeElem64M_head_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {β : Type}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rest : List RWRegion}
    {i : Nat} {v : BitVec 64} {k : Unit → MProg β}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hi : 8 * i + 8 ≤ obs.length) (hoff : 8 * i < 2 ^ 64)
    (hk : MProgOk callees ro tailPost (k ()) ((base, writeElem64 obs i v) :: rest) P Q tailReclaim) :
    MProgOk callees ro tailPost ((writeElem64M base i v).bind k) ((base, obs) :: rest) P Q tailReclaim :=
  MProgOk.writeFieldM_head_bind (l := FieldLens.u64 (8 * i)) hi hoff hk

/-! ### Branching & Loop Hoare Rules (ARM64) -/

/-- Boolean branching rule for `MProgOk`. -/
theorem MProgOk.ite {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {c : Bool} {p1 p2 : MProg α} {rw : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    (ht : c = true → MProgOk callees ro tailPost p1 rw P Q tailReclaim)
    (hf : c = false → MProgOk callees ro tailPost p2 rw P Q tailReclaim) :
    MProgOk callees ro tailPost (if c then p1 else p2) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.ite (fun h => mprogOk_toW (ht h)) (fun h => mprogOk_toW (hf h)))

/-- Decidable `Prop` branching rule for `MProgOk`. -/
theorem MProgOk.ite_prop {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {c : Prop} [Decidable c] {p1 p2 : MProg α} {rw : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    (ht : c → MProgOk callees ro tailPost p1 rw P Q tailReclaim)
    (hf : ¬ c → MProgOk callees ro tailPost p2 rw P Q tailReclaim) :
    MProgOk callees ro tailPost (if c then p1 else p2) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.ite_prop (fun h => mprogOk_toW (ht h)) (fun h => mprogOk_toW (hf h)))

/-- Inductive invariant + decreasing measure rule for `whilePureCondM` (zero manual fuel induction).
    Requires `m s < fuel` on entry and proves the postcondition holds with `cond s' = false`. -/
theorem MProgOk.whilePureCondM_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ : Type}
    (cond : σ → Bool) (body : σ → MProg σ)
    (Inv : σ → List RWRegion → SepProp) (m : σ → Nat)
    (hstep : ∀ s rw, cond s = true →
      MProgOk callees ro tailPost (body s) rw (Inv s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ ⌜m s' < m s⌝ ∗ Inv s' rw') tailReclaim) :
    ∀ {fuel : Nat} {s : σ} {rw : List RWRegion},
      m s < fuel →
      MProgOk callees ro tailPost (whilePureCondM cond body fuel s) rw (Inv s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ ⌜cond s' = false⌝ ∗ Inv s' rw') tailReclaim := by
  intro fuel s rw hfuel
  have h := MProgOkW.whilePureCondM_inv (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    cond body Inv m
    (fun s0 rw0 hc => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact mprogOk_toW (hstep s0 rw0 hc))
    (s := s) (rw := rw) hfuel
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h; exact mprogOk_ofW h

/-- Postcondition-weakened variant of `MProgOk.whilePureCondM_inv`. -/
theorem MProgOk.whilePureCondM_inv_post {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ : Type}
    (cond : σ → Bool) (body : σ → MProg σ)
    (Inv : σ → List RWRegion → SepProp) (m : σ → Nat)
    {Q : σ → List RWRegion → SepProp}
    (hstep : ∀ s rw, cond s = true →
      MProgOk callees ro tailPost (body s) rw (Inv s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ ⌜m s' < m s⌝ ∗ Inv s' rw') tailReclaim)
    (hpost : ∀ s' rw', cond s' = false →
      rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv s' rw' ⊢ |==> Q s' rw')
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : m s < fuel) :
    MProgOk callees ro tailPost (whilePureCondM cond body fuel s) rw (Inv s rw) Q tailReclaim :=
  mprogOk_ofW (MProgOkW.whilePureCondM_inv_post (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    cond body Inv m
    (fun s0 rw0 hc => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact mprogOk_toW (hstep s0 rw0 hc))
    (fun s' rw' hc => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost s' rw' hc)
    (s := s) (rw := rw) hfuel)

/-- Inductive invariant + decreasing measure rule for effectful-condition `whileM`. -/
theorem MProgOk.whileM_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ : Type}
    (cond : σ → MProg Bool) (body : σ → MProg σ)
    (Inv : σ → List RWRegion → SepProp)
    (InvPostCond : Bool → σ → List RWRegion → SepProp)
    (m : σ → Nat)
    (hcond : ∀ s rw,
      MProgOk callees ro tailPost (cond s) rw (Inv s rw)
        (fun b rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ InvPostCond b s rw') tailReclaim)
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (body s) rw (InvPostCond true s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ ⌜m s' < m s⌝ ∗ Inv s' rw') tailReclaim) :
    ∀ {fuel : Nat} {s : σ} {rw : List RWRegion},
      m s < fuel →
      MProgOk callees ro tailPost (whileM cond body fuel s) rw (Inv s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ InvPostCond false s' rw') tailReclaim := by
  intro fuel s rw hfuel
  have h := MProgOkW.whileM_inv (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    cond body Inv InvPostCond m
    (fun s0 rw0 => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact mprogOk_toW (hcond s0 rw0))
    (fun s0 rw0 => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact mprogOk_toW (hstep s0 rw0))
    (s := s) (rw := rw) hfuel
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h; exact mprogOk_ofW h

/-- General Hoare invariant + decreasing measure rule for `whileStepM` allowing the measure
    `meas` to depend on both pure loop state `σ` and mutable read-write regions `rw` (supporting
    multi-block, multi-exit, nested monadic loops with calls, allocas, and field/array lenses). -/
theorem whileStepM_ok_rw {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → List RWRegion → Nat)
    (Post : ρ → List RWRegion → SepProp)
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            match res with
            | .cont s' => ⌜meas s' rw' < meas s rw⌝ ∗ Inv s' rw'
            | .done r => Post r rw') tailReclaim) :
    ∀ {fuel : Nat} {s : σ} {rw : List RWRegion},
      meas s rw < fuel →
      MProgOk callees ro tailPost (whileStepM step fuel s) rw (Inv s rw)
        (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Post r rw') tailReclaim := by
  intro fuel s rw hfuel
  have h := whileStepM_ok_rwW (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    step Inv meas Post
    (fun s0 rw0 => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact mprogOk_toW (hstep s0 rw0))
    (s := s) (rw := rw) hfuel
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h; exact mprogOk_ofW h

/-- General Hoare invariant + decreasing measure rule for `whileStepM` (zero manual fuel
    induction). Supports multi-block, multi-exit, `break`/`continue`, and nested monadic loops
    with calls, allocas, `readFieldM`/`writeFieldM`, and `readElemM`/`writeElemM`. -/
theorem whileStepM_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → SepProp)
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            match res with
            | .cont s' => ⌜meas s' < meas s⌝ ∗ Inv s' rw'
            | .done r => Post r rw') tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOk callees ro tailPost (whileStepM step fuel s) rw (Inv s rw)
      (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Post r rw') tailReclaim :=
  whileStepM_ok_rw step Inv (fun t _ => meas t) Post hstep hfuel

/-- Postcondition-weakened variant of `whileStepM_ok`. -/
theorem whileStepM_ok_post {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → SepProp)
    {Q : ρ → List RWRegion → SepProp}
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            match res with
            | .cont s' => ⌜meas s' < meas s⌝ ∗ Inv s' rw'
            | .done r => Post r rw') tailReclaim)
    (hpost : ∀ r rw', rwRegionsOwn rw' ∗ regionsOwn ro ∗ Post r rw' ⊢ |==> Q r rw')
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOk callees ro tailPost (whileStepM step fuel s) rw (Inv s rw) Q tailReclaim :=
  mprogOk_ofW (whileStepM_ok_postW (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    step Inv meas Post
    (fun s0 rw0 => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact mprogOk_toW (hstep s0 rw0))
    (fun r rw' => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost r rw')
    (s := s) (rw := rw) hfuel)

/-- Alias for `whileStepM_ok` matching `MProgOk.whilePureCondM_inv` / `MProgOk.whileM_inv`. -/
theorem MProgOk.whileStepM_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → SepProp)
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            match res with
            | .cont s' => ⌜meas s' < meas s⌝ ∗ Inv s' rw'
            | .done r => Post r rw') tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOk callees ro tailPost (whileStepM step fuel s) rw (Inv s rw)
      (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Post r rw') tailReclaim :=
  whileStepM_ok step Inv meas Post hstep hfuel

/-- Indexed loop Hoare invariant rule for `forRangeFromM`. -/
theorem MProgOk.forRangeFromM_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ : Type}
    (start count : Nat) (body : Nat → σ → MProg σ)
    (Inv : Nat → σ → List RWRegion → SepProp)
    (hstep : ∀ i s rw, start ≤ i → i < start + count →
      MProgOk callees ro tailPost (body i s) rw (Inv i s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv (i + 1) s' rw') tailReclaim) :
    ∀ {s : σ} {rw : List RWRegion},
      MProgOk callees ro tailPost (forRangeFromM start count body s) rw (Inv start s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv (start + count) s' rw') tailReclaim := by
  intro s rw
  have h := MProgOkW.forRangeFromM_inv (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    start count body Inv
    (fun i s0 rw0 hlo hhi => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact
        mprogOk_toW (hstep i s0 rw0 hlo hhi))
    (s := s) (rw := rw)
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h; exact mprogOk_ofW h

/-- Indexed loop Hoare invariant rule for `forRangeM`. -/
theorem MProgOk.forRangeM_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ : Type}
    (n : Nat) (body : Nat → σ → MProg σ)
    (Inv : Nat → σ → List RWRegion → SepProp)
    (hstep : ∀ i s rw, i < n →
      MProgOk callees ro tailPost (body i s) rw (Inv i s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv (i + 1) s' rw') tailReclaim)
    {s : σ} {rw : List RWRegion} :
    MProgOk callees ro tailPost (forRangeM n body s) rw (Inv 0 s rw)
      (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv n s' rw') tailReclaim := by
  have h := MProgOkW.forRangeM_inv (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    n body Inv
    (fun i s0 rw0 hi => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact
        mprogOk_toW (hstep i s0 rw0 hi))
    (s := s) (rw := rw)
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h; exact mprogOk_ofW h

/-- Step-indexed loop Hoare invariant rule for `repeatM`. -/
theorem MProgOk.repeatM_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ : Type}
    (k : Nat) (step : σ → MProg σ)
    (Inv : Nat → σ → List RWRegion → SepProp)
    (hstep : ∀ i s rw, i < k →
      MProgOk callees ro tailPost (step s) rw (Inv i s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv (i + 1) s' rw') tailReclaim)
    {s : σ} {rw : List RWRegion} :
    MProgOk callees ro tailPost (repeatM k step s) rw (Inv 0 s rw)
      (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv k s' rw') tailReclaim := by
  have h := MProgOkW.repeatM_inv (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    k step Inv
    (fun i s0 rw0 hi => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact
        mprogOk_toW (hstep i s0 rw0 hi))
    (s := s) (rw := rw)
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h; exact mprogOk_ofW h

/-- Step-independent Hoare invariant rule for `repeatM`. -/
theorem MProgOk.repeatM_inv_const {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ : Type}
    (k : Nat) (step : σ → MProg σ)
    (Inv : σ → List RWRegion → SepProp)
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (step s) rw (Inv s rw)
        (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv s' rw') tailReclaim)
    {s : σ} {rw : List RWRegion} :
    MProgOk callees ro tailPost (repeatM k step s) rw (Inv s rw)
      (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv s' rw') tailReclaim :=
  MProgOk.repeatM_inv k step (fun _ t rw0 => Inv t rw0) (fun _ t rw0 _ => hstep t rw0)

/-! ### Framed Call Rules (ARM64) -/

/-- Ergonomic direct-call rule when the callee touches only a prefix `rwSub` of the read-write
    regions `rwSub ++ rwKeep` and a sub-frame `PSub` of `PSub ∗ PKeep`, automatically framing
    `rwKeep`, `regionsOwn ro`, and `PKeep` across the call. -/
theorem MProgOk.call_framed {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {rwSub rwKeep : List RWRegion} {PSub PKeep : SepProp}
    {Q : α → List RWRegion → SepProp}
    {spec : IRCallSpec} {RSub : SepProp}
    {rwSubOut : List Val → List RWRegion} {PSubOut : List Val → SepProp}
    (hcall : callees.hasCall sym spec)
    (hpre : rwRegionsOwn rwSub ∗ PSub ⊢ |==> (spec.pre args ∗ RSub))
    (hpost : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      spec.post args rv ∗ RSub ⊢ |==> (rwRegionsOwn (rwSubOut rv) ∗ PSubOut rv))
    (hk : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      MProgOk callees ro tailPost (k rv) (rwSubOut rv ++ rwKeep) (PSubOut rv ∗ PKeep) Q tailReclaim) :
    MProgOk callees ro tailPost (.call sym args rc k) (rwSub ++ rwKeep) (PSub ∗ PKeep) Q tailReclaim :=
  mprogOk_ofW (MProgOkW.call_framed (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    (spec := spec.toW) (RSub := RSub) (rwSubOut := rwSubOut) (PSubOut := PSubOut)
    hcall
    (by simp only [rwRegionsOwnW_arm64_eq]; exact hpre)
    (fun rv hlen hi64 => by simp only [rwRegionsOwnW_arm64_eq]; exact hpost rv hlen hi64)
    (fun rv hlen hi64 => mprogOk_toW (hk rv hlen hi64)))

/-- Direct-call rule when the callee does not touch any `rw` or `ro` regions, only a sub-frame
    `PSub` of `PSub ∗ PKeep`. -/
theorem MProgOk.call_frame_rw {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {rw : List RWRegion} {PSub PKeep : SepProp}
    {Q : α → List RWRegion → SepProp}
    {spec : IRCallSpec} {RSub : SepProp} {PSubOut : List Val → SepProp}
    (hcall : callees.hasCall sym spec)
    (hpre : PSub ⊢ |==> (spec.pre args ∗ RSub))
    (hpost : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      spec.post args rv ∗ RSub ⊢ |==> PSubOut rv)
    (hk : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      MProgOk callees ro tailPost (k rv) rw (PSubOut rv ∗ PKeep) Q tailReclaim) :
    MProgOk callees ro tailPost (.call sym args rc k) rw (PSub ∗ PKeep) Q tailReclaim :=
  mprogOk_ofW (MProgOkW.call_frame_rw (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (tailReclaim := tailReclaim)
    (spec := spec.toW) (RSub := RSub) (PSubOut := PSubOut)
    hcall hpre hpost (fun rv hlen hi64 => mprogOk_toW (hk rv hlen hi64)))

end VDec.Transfer
