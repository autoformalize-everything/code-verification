/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.FunctionalizeCore
public import ProofLib.VDec.Transfer.Sim

/-!
# Hybrid Functionalization over Mutable `MProg` (`VDec.Transfer.Functionalize`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Re-exports `VDec.Transfer.FunctionalizeCore` together with ARM64 `MProgOk` /
  `MProgRefines` specializations and end-to-end `AtomSep.AbiCallOk` byte-loop wrappers
  (`funcByteLoop_abi_void_sound`, `funcByteLoop_abi_sound`).
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High

theorem MProgOk.of_funcPure {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β : Type}
    {f : α → β} {a : α} {Pre : α → Prop} {Post : β → Prop}
    {rw : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hpre : Pre a)
    (hspec : ∀ x, Pre x → Post (f x))
    (hpost : Post (f a) → rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢ |==> Q (f a) rw) :
    MProgOk callees ro tailPost (funcPure f a) rw P Q :=
  MProgOk.ret (hpost (hspec a hpre))

theorem MProgOk.of_funcPure_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β γ : Type}
    {f : α → β} {a : α} {k : β → MProg γ} {Pre : α → Prop} {Post : β → Prop}
    {rw : List RWRegion} {P : SepProp} {Q : γ → List RWRegion → SepProp}
    (hpre : Pre a)
    (hspec : ∀ x, Pre x → Post (f x))
    (hk : Post (f a) → MProgOk callees ro tailPost (k (f a)) rw P Q) :
    MProgOk callees ro tailPost ((funcPure f a).bind k) rw P Q :=
  mprogOk_ofW (MProgOkW.of_funcPure_bind (W := arm64VDecWorld) (callees := callees.toW)
    hpre hspec (fun hp => mprogOk_toW (hk hp)))

theorem MProgOk.of_funcPure_refines {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β : Type}
    {f : α → β} {a : α} {pBin : MProg β} {Pre : α → Prop} {Post : β → Prop}
    {rw : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (href : MProgRefines callees ro (funcPure f a) pBin)
    (hpre : Pre a)
    (hspec : ∀ x, Pre x → Post (f x))
    (hpost : Post (f a) → rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢ |==> Q (f a) rw) :
    MProgOk callees ro tailPost pBin rw P Q :=
  href tailPost rw P Q (MProgOk.of_funcPure hpre hspec hpost)

theorem MProgOk.of_evalMProgPure_bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β : Type}
    {p : MProg α} {k : α → MProg β} {rw rw' : List RWRegion} {a : α}
    {P : SepProp} {Q : β → List RWRegion → SepProp}
    (heval : evalMProgPure (sepRegionsToMem ro) p rw = some (a, rw'))
    (hk : MProgOk callees ro tailPost (k a) rw' P Q) :
    MProgOk callees ro tailPost (p.bind k) rw P Q :=
  mprogOk_ofW (MProgOkW.of_evalMProgPure_bind (W := arm64VDecWorld) (callees := callees.toW)
    heval (mprogOk_toW hk))

theorem funcStateStep {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β : Type}
    {f : List RWRegion → Option (α × List RWRegion)}
    {p : MProg α} {k : α → MProg β}
    {rw rw' : List RWRegion} {a : α} {P : SepProp}
    {Q : β → List RWRegion → SepProp}
    (hfunc : FunctionalizesState (sepRegionsToMem ro) f p)
    (hf : f rw = some (a, rw'))
    (hk : MProgOk callees ro tailPost (k a) rw' P Q) :
    MProgOk callees ro tailPost (p.bind k) rw P Q :=
  MProgOk.of_evalMProgPure_bind (hfunc rw a rw' hf) hk

theorem ofState {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α : Type}
    {f : List RWRegion → Option (α × List RWRegion)}
    {p : MProg α} {rw rw' : List RWRegion} {a : α} {P : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hfunc : FunctionalizesState (sepRegionsToMem ro) f p)
    (hf : f rw = some (a, rw'))
    (hpost : rwRegionsOwn rw' ∗ regionsOwn ro ∗ P ⊢ |==> Q a rw') :
    MProgOk callees ro tailPost p rw P Q :=
  MProgOk.of_evalMProgPure (hfunc rw a rw' hf) hpost

theorem funcStateStep_spec {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β : Type}
    {f : List RWRegion → Option (α × List RWRegion)}
    {p : MProg α} {k : α → MProg β}
    {Pre : List RWRegion → Prop} {Post : α → List RWRegion → Prop}
    {rw : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hfunc : FunctionalizesState (sepRegionsToMem ro) f p)
    (hpre : Pre rw)
    (hspec : ∀ rw0, Pre rw0 → ∃ a rw', f rw0 = some (a, rw') ∧ Post a rw')
    (hk : ∀ a rw', Post a rw' → MProgOk callees ro tailPost (k a) rw' P Q) :
    MProgOk callees ro tailPost (p.bind k) rw P Q := by
  obtain ⟨a, rw', hf, hpost⟩ := hspec rw hpre
  exact funcStateStep hfunc hf (hk a rw' hpost)

theorem funcStructUpdate {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {S α β : Type}
    {c : StructCodec S} {base : BitVec 64}
    {Pre : S → Prop} {Post : S × α → Prop}
    {f : S → S × α} {p : MProg α} {k : α → MProg β}
    {s : S} {rest : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hfunc : FunctionalizesStruct (sepRegionsToMem ro) c base Pre f p)
    (hspec : ∀ s0, Pre s0 → Post (f s0))
    (hpre : Pre s)
    (hk : Post (f s) →
      MProgOk callees ro tailPost (k (f s).2) ((base, c.encode (f s).1) :: rest) P Q) :
    MProgOk callees ro tailPost (p.bind k) ((base, c.encode s) :: rest) P Q :=
  MProgOk.of_evalMProgPure_bind (hfunc s rest hpre) (hk (hspec s hpre))

theorem funcStructUpdate_standalone {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {S α : Type}
    {c : StructCodec S} {base : BitVec 64}
    {Pre : S → Prop} {Post : S × α → Prop}
    {f : S → S × α} {p : MProg α}
    {s : S} {rest : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    (hfunc : FunctionalizesStruct (sepRegionsToMem ro) c base Pre f p)
    (hspec : ∀ s0, Pre s0 → Post (f s0))
    (hpre : Pre s)
    (hpost : Post (f s) →
      structOwn c base (f s).1 ∗ rwRegionsOwn rest ∗ regionsOwn ro ∗ P ⊢ |==>
        Q (f s).2 ((base, c.encode (f s).1) :: rest)) :
    MProgOk callees ro tailPost p ((base, c.encode s) :: rest) P Q :=
  mprogOk_ofW (funcStructUpdateW_standalone (W := arm64VDecWorld) (callees := callees.toW)
    hfunc hspec hpre fun hp => by
      have h := hpost hp
      simp only [structOwnW, structOwn, rwBytesOwnW_arm64_eq, rwRegionsOwnW_arm64_eq,
        regionsOwnW_arm64_eq] at h ⊢
      exact h)

theorem funcStructUpdate_void {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {S β : Type}
    {c : StructCodec S} {base : BitVec 64}
    {Pre Post : S → Prop} {f : S → S} {p : MProg Unit} {k : Unit → MProg β}
    {s : S} {rest : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hfunc : ∀ (s0 : S) (r : List RWRegion), Pre s0 →
      evalMProgPure (sepRegionsToMem ro) p ((base, c.encode s0) :: r) =
        some ((), (base, c.encode (f s0)) :: r))
    (hspec : ∀ s0, Pre s0 → Post (f s0))
    (hpre : Pre s)
    (hk : Post (f s) →
      MProgOk callees ro tailPost (k ()) ((base, c.encode (f s)) :: rest) P Q) :
    MProgOk callees ro tailPost (p.bind k) ((base, c.encode s) :: rest) P Q :=
  MProgOk.of_evalMProgPure_bind (hfunc s rest hpre) (hk (hspec s hpre))

theorem funcByteLoop {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β : Type}
    {base : BitVec 64} {rest : List RWRegion}
    {f : List (BitVec 8) → List (BitVec 8)}
    {Pre Post : List (BitVec 8) → Prop}
    {p : MProg α} {k : α → MProg β} {a : α}
    {bs : List (BitVec 8)} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hmatch : ∀ bs0, Pre bs0 →
      evalMProgPure (sepRegionsToMem ro) p (RWRegion.init base bs0 :: rest) =
        some (a, RWRegion.init base (f bs0) :: rest))
    (hspec : ∀ bs0, Pre bs0 → Post (f bs0))
    (hpre : Pre bs)
    (hk : Post (f bs) →
      MProgOk callees ro tailPost (k a) (RWRegion.init base (f bs) :: rest) P Q) :
    MProgOk callees ro tailPost (p.bind k) (RWRegion.init base bs :: rest) P Q :=
  MProgOk.of_evalMProgPure_bind (hmatch bs hpre) (hk (hspec bs hpre))

theorem funcByteLoop_forRangeM {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {β : Type}
    {base : BitVec 64} {rest : List RWRegion} {n len : Nat}
    {stepM : Nat → Unit → MProg Unit}
    {stepPure : Nat → List (BitVec 8) → List (BitVec 8)}
    {Post : List (BitVec 8) → Prop} {k : Unit → MProg β}
    {bs : List (BitVec 8)} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hlen : bs.length = len)
    (hstep : ∀ i cur, i < n → cur.length = len →
      evalMProgPure (sepRegionsToMem ro) (stepM i ()) (RWRegion.init base cur :: rest) =
        some ((), RWRegion.init base (stepPure i cur) :: rest) ∧
      (stepPure i cur).length = len)
    (hspec : Post (forRangePure n stepPure bs))
    (hk : Post (forRangePure n stepPure bs) → (forRangePure n stepPure bs).length = len →
      MProgOk callees ro tailPost (k ())
        (RWRegion.init base (forRangePure n stepPure bs) :: rest) P Q) :
    MProgOk callees ro tailPost ((forRangeM n stepM ()).bind k)
      (RWRegion.init base bs :: rest) P Q :=
  mprogOk_ofW (funcByteLoopW_forRangeM (W := arm64VDecWorld) (callees := callees.toW)
    hlen hstep hspec (fun hp hl => mprogOk_toW (hk hp hl)))

theorem funcSliceLoop {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β : Type}
    {sl : VDec.High.ByteSlice} {rest : List RWRegion}
    {f : List (BitVec 8) → List (BitVec 8)}
    {Pre Post : List (BitVec 8) → Prop}
    {p : MProg α} {k : α → MProg β} {a : α}
    {bs : List (BitVec 8)} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hlen : bs.length = sl.len)
    (hflen : ∀ bs0, bs0.length = sl.len → Pre bs0 → (f bs0).length = sl.len)
    (hmatch : ∀ bs0, bs0.length = sl.len → Pre bs0 →
      evalMProgPure (sepRegionsToMem ro) p (RWRegion.init sl.base bs0 :: rest) =
        some (a, RWRegion.init sl.base (f bs0) :: rest))
    (hspec : ∀ bs0, bs0.length = sl.len → Pre bs0 → Post (f bs0))
    (hpre : Pre bs)
    (hk : Post (f bs) → (f bs).length = sl.len →
      MProgOk callees ro tailPost (k a) (RWRegion.init sl.base (f bs) :: rest) P Q) :
    MProgOk callees ro tailPost (p.bind k) (RWRegion.init sl.base bs :: rest) P Q :=
  MProgOk.of_evalMProgPure_bind (hmatch bs hlen hpre)
    (hk (hspec bs hlen hpre) (hflen bs hlen hpre))

theorem funcByteLoop_abi_void_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (argCount : Nat) {entryBin : FnBlockInHint}
    (preP : MachineRegs → Prop)
    (roOf : MachineRegs → List SepRegion)
    (baseOf : MachineRegs → BitVec 64)
    (bsIn : MachineRegs → List (BitVec 8))
    (restOf : MachineRegs → List RWRegion)
    (f : MachineRegs → List (BitVec 8) → List (BitVec 8))
    (fuelOf : MachineRegs → Nat)
    (srcProg : MachineRegs → MProg (List Val))
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs 0)
    (honly : OnlyArgsRets argCount 0
      (stateVoidAbiSpec (hints.layout.frameSize + hints.layout.maxCalleeStack)
        preP roOf
        (fun rb => RWRegion.init (baseOf rb) (bsIn rb) :: restOf rb)
        (fun rb => RWRegion.init (baseOf rb) (f rb (bsIn rb)) :: restOf rb)))
    (hfunc : ∀ rb : MachineRegs, preP rb →
      evalMProgPure (sepRegionsToMem (roOf rb)) (srcProg rb)
        (RWRegion.init (baseOf rb) (bsIn rb) :: restOf rb) =
        some ([], RWRegion.init (baseOf rb) (f rb (bsIn rb)) :: restOf rb))
    (href : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), preP rb →
      MProgPureRefines (sepRegionsToMem (roOf rb))
        (allocasToRWRegions ab fn.allocas 0)
        (srcProg rb)
        (evalMonadicFuel fn (symAddrOfSigs pl m.symSigs) ab (fuelOf rb) fn.entry
          (readCallArgVals rb argCount)))
    (harg : argCount ≤ 8 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stateVoidAbiSpec (hints.layout.frameSize + hints.layout.maxCalleeStack)
        preP roOf
        (fun rb => RWRegion.init (baseOf rb) (bsIn rb) :: restOf rb)
        (fun rb => RWRegion.init (baseOf rb) (f rb (bsIn rb)) :: restOf rb)) :=
  liftFnAtom_transfer_mprogPure_void_sound atom m hints fn argCount
    preP roOf
    (fun rb => RWRegion.init (baseOf rb) (bsIn rb) :: restOf rb)
    (fun rb => RWRegion.init (baseOf rb) (f rb (bsIn rb)) :: restOf rb)
    fuelOf srcProg hctx hdec hall64 hentryBin hlocs hrets honly hfunc href harg

theorem funcByteLoop_abi_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (argCount : Nat) {entryBin : FnBlockInHint}
    (preP : MachineRegs → Prop)
    (roOf : MachineRegs → List SepRegion)
    (baseOf : MachineRegs → BitVec 64)
    (bsIn : MachineRegs → List (BitVec 8))
    (restOf : MachineRegs → List RWRegion)
    (retFn : MachineRegs → BitVec 64)
    (f : MachineRegs → List (BitVec 8) → List (BitVec 8))
    (fuelOf : MachineRegs → Nat)
    (srcProg : MachineRegs → MProg (List Val))
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs 1)
    (honly : OnlyArgsRets argCount 1
      (stateAbiSpec (hints.layout.frameSize + hints.layout.maxCalleeStack)
        preP roOf
        (fun rb => RWRegion.init (baseOf rb) (bsIn rb) :: restOf rb)
        retFn
        (fun rb => RWRegion.init (baseOf rb) (f rb (bsIn rb)) :: restOf rb)))
    (hfunc : ∀ rb : MachineRegs, preP rb →
      evalMProgPure (sepRegionsToMem (roOf rb)) (srcProg rb)
        (RWRegion.init (baseOf rb) (bsIn rb) :: restOf rb) =
        some ([.i64 (retFn rb)], RWRegion.init (baseOf rb) (f rb (bsIn rb)) :: restOf rb))
    (href : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), preP rb →
      MProgPureRefines (sepRegionsToMem (roOf rb))
        (allocasToRWRegions ab fn.allocas 0)
        (srcProg rb)
        (evalMonadicFuel fn (symAddrOfSigs pl m.symSigs) ab (fuelOf rb) fn.entry
          (readCallArgVals rb argCount)))
    (harg : argCount ≤ 8 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stateAbiSpec (hints.layout.frameSize + hints.layout.maxCalleeStack)
        preP roOf
        (fun rb => RWRegion.init (baseOf rb) (bsIn rb) :: restOf rb)
        retFn
        (fun rb => RWRegion.init (baseOf rb) (f rb (bsIn rb)) :: restOf rb)) :=
  liftFnAtom_transfer_mprogPure_sound atom m hints fn argCount
    preP roOf
    (fun rb => RWRegion.init (baseOf rb) (bsIn rb) :: restOf rb)
    retFn
    (fun rb => RWRegion.init (baseOf rb) (f rb (bsIn rb)) :: restOf rb)
    fuelOf srcProg hctx hdec hall64 hentryBin hlocs hrets honly hfunc href harg

theorem hybrid_block_refines {α β γ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    {preSrc preBin : MProg α}
    {innerSrc innerBin : α → MProg β}
    {postSrc postBin : α → β → MProg γ}
    (hpre : MProgRefines callees ro preSrc preBin)
    (hinner : ∀ a, MProgRefines callees ro (innerSrc a) (innerBin a))
    (hpost : ∀ a b, MProgRefines callees ro (postSrc a b) (postBin a b)) :
    MProgRefines callees ro
      (preSrc.bind (fun a => (innerSrc a).bind (postSrc a)))
      (preBin.bind (fun a => (innerBin a).bind (postBin a))) :=
  mprogRefines_ofW (hybrid_block_refinesW arm64VDecWorld callees.toW ro
    (mprogRefines_toW hpre) (fun a => mprogRefines_toW (hinner a))
    (fun a b => mprogRefines_toW (hpost a b)))

theorem hybrid_block_transfer {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β γ : Type}
    {preM : MProg α}
    {innerSrc innerBin : α → MProg β}
    {fInner : α → List RWRegion → Option (β × List RWRegion)}
    {postM : α → β → MProg γ}
    {rw : List RWRegion} {P : SepProp}
    {Mid : α → List RWRegion → SepProp}
    {PreInner : α → List RWRegion → Prop}
    {PostInner : α → β → List RWRegion → Prop}
    {Q : γ → List RWRegion → SepProp}
    (hpreM : MProgOk callees ro tailPost preM rw P
      (fun a rw1 => rwRegionsOwn rw1 ∗ regionsOwn ro ∗ ⌜PreInner a rw1⌝ ∗ Mid a rw1))
    (hfunc : ∀ a, FunctionalizesState (sepRegionsToMem ro) (fInner a) (innerSrc a))
    (hspec : ∀ a rw1, PreInner a rw1 → ∃ b rw2, fInner a rw1 = some (b, rw2) ∧ PostInner a b rw2)
    (href : ∀ a, MProgRefines callees ro (innerSrc a) (innerBin a))
    (hpostM : ∀ a b rw1 rw2, PostInner a b rw2 →
      MProgOk callees ro tailPost (postM a b) rw2 (Mid a rw1) Q) :
    MProgOk callees ro tailPost
      (preM.bind (fun a => (innerBin a).bind (postM a))) rw P Q :=
  mprogOk_ofW (hybrid_block_transferW (W := arm64VDecWorld) (callees := callees.toW)
    (by
      have h := mprogOk_toW hpreM
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact h)
    hfunc hspec (fun a => mprogRefines_toW (href a))
    (fun a b rw1 rw2 hp => mprogOk_toW (hpostM a b rw1 rw2 hp)))

theorem hybrid_struct_block_transfer {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α S β γ : Type}
    {c : StructCodec S} {base : BitVec 64}
    {preM : MProg α}
    {innerSrc innerBin : α → MProg β}
    {fStruct : α → S → S × β}
    {postM : α → β → MProg γ}
    {rw : List RWRegion} {P : SepProp}
    {Mid : α → S → List RWRegion → SepProp}
    {PreS : α → S → Prop} {PostS : α → S × β → Prop}
    {Q : γ → List RWRegion → SepProp}
    (hpreM : MProgOk callees ro tailPost preM rw P
      (fun a rw1 => rwRegionsOwn rw1 ∗ regionsOwn ro ∗
        ∃ₛ s, ∃ₛ rest, ⌜rw1 = (base, c.encode s) :: rest ∧ PreS a s⌝ ∗ Mid a s rest))
    (hfunc : ∀ a, FunctionalizesStruct (sepRegionsToMem ro) c base (PreS a) (fStruct a)
      (innerSrc a))
    (hspec : ∀ a s, PreS a s → PostS a (fStruct a s))
    (href : ∀ a, MProgRefines callees ro (innerSrc a) (innerBin a))
    (hpostM : ∀ a s rest, PostS a (fStruct a s) →
      MProgOk callees ro tailPost (postM a (fStruct a s).2)
        ((base, c.encode (fStruct a s).1) :: rest) (Mid a s rest) Q) :
    MProgOk callees ro tailPost
      (preM.bind (fun a => (innerBin a).bind (postM a))) rw P Q :=
  mprogOk_ofW (hybrid_struct_block_transferW (W := arm64VDecWorld) (callees := callees.toW)
    (by
      have h := mprogOk_toW hpreM
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact h)
    hfunc hspec (fun a => mprogRefines_toW (href a))
    (fun a s rest hp => mprogOk_toW (hpostM a s rest hp)))

theorem hybrid_slice_block_transfer {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {α β γ : Type}
    {sl : VDec.High.ByteSlice}
    {preM : MProg α}
    {innerSrc innerBin : α → MProg β}
    {retOf : α → β}
    {fBytes : α → List (BitVec 8) → List (BitVec 8)}
    {postM : α → β → MProg γ}
    {rw : List RWRegion} {P : SepProp}
    {Mid : α → List (BitVec 8) → List RWRegion → SepProp}
    {PreB PostB : α → List (BitVec 8) → Prop}
    {Q : γ → List RWRegion → SepProp}
    (hpreM : MProgOk callees ro tailPost preM rw P
      (fun a rw1 => rwRegionsOwn rw1 ∗ regionsOwn ro ∗
        ∃ₛ bs, ∃ₛ rest,
          ⌜rw1 = RWRegion.init sl.base bs :: rest ∧ bs.length = sl.len ∧ PreB a bs⌝ ∗
            Mid a bs rest))
    (hflen : ∀ a bs, bs.length = sl.len → PreB a bs → (fBytes a bs).length = sl.len)
    (hmatch : ∀ a bs rest, bs.length = sl.len → PreB a bs →
      evalMProgPure (sepRegionsToMem ro) (innerSrc a) (RWRegion.init sl.base bs :: rest) =
        some (retOf a, RWRegion.init sl.base (fBytes a bs) :: rest))
    (hspec : ∀ a bs, bs.length = sl.len → PreB a bs → PostB a (fBytes a bs))
    (href : ∀ a, MProgRefines callees ro (innerSrc a) (innerBin a))
    (hpostM : ∀ a bs rest, PostB a (fBytes a bs) → (fBytes a bs).length = sl.len →
      MProgOk callees ro tailPost (postM a (retOf a))
        (RWRegion.init sl.base (fBytes a bs) :: rest) (Mid a bs rest) Q) :
    MProgOk callees ro tailPost
      (preM.bind (fun a => (innerBin a).bind (postM a))) rw P Q :=
  mprogOk_ofW (hybrid_slice_block_transferW (W := arm64VDecWorld) (callees := callees.toW)
    (by
      have h := mprogOk_toW hpreM
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact h)
    hflen hmatch hspec (fun a => mprogRefines_toW (href a))
    (fun a bs rest hp hl => mprogOk_toW (hpostM a bs rest hp hl)))

end VDec.Transfer
